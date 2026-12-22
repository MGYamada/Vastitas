use super::*;
use crate::storage::{
    Access, Coefficient, GemmMode, Layout, Literal, NumericalPolicy, Scalar,
    functions::OwnedType,
    source::{
        Action, Evaluation, Extent, Gram, Numerical, NumericalResult, Parameter, ResultType,
        RuntimeAction, RuntimeLayout, RuntimeNumerical, Transform,
    },
};

// Optional `alpha` and `beta` GEMM coefficients.
type GemmCoefficients = (Option<Coefficient<String>>, Option<Coefficient<String>>);

const RESOURCE_PARAMETER_TYPES: &str = "resource parameters require Nat/Int/Bool/Unit values, storage, numerical space/basis/map, involution or metric contracts";

// Bounds that the kernel's decoder (`ResourceSource.Wire`, in
// `ResourceProtocol.lean`) writes as literals, not as keys of
// `compiler-limits.json`. A request beyond one is malformed for the decoder,
// so the frontend reports the source construct first. Each value must equal
// the decoder's: `gram` bounds the entries, and `tensorOperation` and
// `treePort` bound the axis numbers.
const MAX_DIAGONAL_ENTRIES: usize = 4096;
const MAX_TENSOR_AXES: u64 = 3;

// The fuel with which the decoder (`statements`, called from `function`)
// reads the body of one resource function. The value must equal the
// decoder's.
const MAX_RESOURCE_STATEMENTS: usize = 4096;

// The bound of the kernel's checker on the pure fragments of a program
// (`validFragments` in `ResourcePure.lean`): one for every `value` statement
// and one for the `value` block that ends a resource function. The checker
// refuses more as a malformed table of fragments, without a place in the
// source. The value must equal the checker's.
pub(crate) const MAX_RESOURCE_VALUE_BLOCKS: usize = 4096;

/// Whether the kernel's decoder reads `statements` with `fuel`. Every
/// statement of a block takes one unit of the fuel of its block, and both arms
/// of an `if` start with what is left after the `if`. So a statement is read
/// when it, the statements before it in its block, and for every enclosing
/// `if` that `if` and the statements before it, are at most `fuel` together.
fn decodable(statements: &[crate::storage::source::Statement], fuel: usize) -> bool {
    use crate::storage::source::Statement;
    statements.len() <= fuel
        && statements
            .iter()
            .enumerate()
            .all(|(index, statement)| match statement {
                Statement::Branch { yes, no, .. } | Statement::BranchValue { yes, no, .. } => {
                    let rest = fuel - index - 1;
                    decodable(yes, rest) && decodable(no, rest)
                }
                _ => true,
            })
}

/// The `value` blocks of a resource function: its `value` statements, in
/// both arms of every `if`, and the block that ends it.
pub(crate) fn value_blocks(function: &crate::storage::source::Function) -> usize {
    use crate::storage::source::Statement;
    fn statements(body: &[Statement]) -> usize {
        body.iter()
            .map(|statement| match statement {
                Statement::Value { .. } => 1,
                Statement::Branch { yes, no, .. } | Statement::BranchValue { yes, no, .. } => {
                    statements(yes) + statements(no)
                }
                _ => 0,
            })
            .sum()
    }
    statements(&function.body) + 1
}

impl Parser {
    fn resource_number(&mut self) -> Result<u64, Diagnostic> {
        let token = self.advance();
        if let TokenKind::Number(number) = token.kind {
            return number.parse().map_err(|_| {
                diagnostic(
                    "E_RESOURCE_LIMIT",
                    "resource integer exceeds 64 bits",
                    token.span,
                )
            });
        }
        Err(diagnostic(
            "E_PARSE",
            "expected a nonnegative resource integer",
            token.span,
        ))
    }

    fn runtime_extent(&mut self) -> Result<Extent, Diagnostic> {
        if matches!(self.peek().kind, TokenKind::Number(_)) {
            Ok(Extent::Literal {
                value: self.resource_number()?,
            })
        } else {
            Ok(Extent::Slot {
                name: self.name()?.0,
            })
        }
    }

    // Static `borrow` and the runtime forms share one spelling table; only
    // their established diagnostic codes and wording differ.
    fn access_mode(&mut self, code: &str, subject: &str) -> Result<Access, Diagnostic> {
        if self.consume("read") {
            Ok(Access::Read)
        } else if self.consume("write") {
            Ok(Access::Write)
        } else if self.consume("read_write") {
            Ok(Access::ReadWrite)
        } else {
            Err(diagnostic(
                code,
                format!("{subject} requires read, write or read_write"),
                self.peek().span,
            ))
        }
    }

    fn runtime_access(&mut self) -> Result<Access, Diagnostic> {
        self.access_mode("E_RESOURCE_TYPE", "runtime access")
    }

    fn runtime_layout(&mut self) -> Result<RuntimeLayout, Diagnostic> {
        self.expect("runtime_layout")?;
        self.expect("(")?;
        let rows = self.runtime_extent()?;
        self.expect(",")?;
        let columns = self.runtime_extent()?;
        self.expect(",")?;
        let leading = self.runtime_extent()?;
        self.expect(",")?;
        let transposed = self.resource_boolean()?;
        self.expect(")")?;
        Ok(RuntimeLayout {
            rows,
            columns,
            leading,
            transposed,
        })
    }

    fn gram_integer(&mut self) -> Result<String, Diagnostic> {
        let negative = self.consume("-");
        let token = self.advance();
        if let TokenKind::Number(number) = token.kind {
            return Ok(if negative {
                format!("-{number}")
            } else {
                number
            });
        }
        Err(diagnostic(
            "E_PARSE",
            "Gram entries require exact integer literals",
            token.span,
        ))
    }

    fn resource_scalar(&mut self) -> Result<Scalar, Diagnostic> {
        Ok(match self.numerical_representation()? {
            NumericalRepresentation::Real32 => Scalar::F32,
            NumericalRepresentation::Complex32 => Scalar::ComplexF32,
            NumericalRepresentation::Real64 => Scalar::F64,
            NumericalRepresentation::Complex64 => Scalar::ComplexF64,
        })
    }

    fn resource_layout(&mut self) -> Result<Layout, Diagnostic> {
        self.expect("layout")?;
        self.expect("(")?;
        let offset = self.resource_number()?;
        self.expect(",")?;
        let rows = self.resource_number()?;
        self.expect(",")?;
        let columns = self.resource_number()?;
        self.expect(",")?;
        let leading = self.resource_number()?;
        self.expect(",")?;
        let transposed = self.resource_boolean()?;
        self.expect(")")?;
        Ok(Layout {
            offset,
            rows,
            columns,
            leading,
            transposed,
        })
    }

    fn resource_boolean(&mut self) -> Result<bool, Diagnostic> {
        if self.consume("true") {
            Ok(true)
        } else if self.consume("false") {
            Ok(false)
        } else {
            Err(diagnostic(
                "E_RESOURCE_TYPE",
                "this resource profile requires a literal condition",
                self.peek().span,
            ))
        }
    }

    fn resource_owned(&mut self) -> Result<OwnedType, Diagnostic> {
        self.expect("Owned")?;
        self.expect("<")?;
        let scalar = self.resource_scalar()?;
        self.expect(",")?;
        let elements = self.resource_number()?;
        self.expect(">")?;
        let initialized = if self.consume("initialized") {
            self.delimited_list("[", "]", Self::resource_layout)?
        } else {
            Vec::new()
        };
        Ok(OwnedType {
            scalar,
            elements,
            initialized,
        })
    }

    /// A type in a scalar position of a resource function: a value parameter,
    /// a scalar binding or the result type. The kernel's decoder reads these
    /// positions with `Indexed.Wire.pureType`, which admits `Nat`, `Int`,
    /// `Bool`, `Unit`, `Pair<Nat>` and `Pair<Int>` only. The frontend admits
    /// the same types, so another type is a diagnostic at its own span and
    /// not a wire error at the manifest (#702). The kernel decides where a
    /// pair is valid.
    fn resource_pure_type(&mut self, code: &str, message: &str) -> Result<Type, Diagnostic> {
        let start = self.peek().span;
        let ty = self.ty()?;
        let pure = match &ty {
            Type::Named { name } => matches!(name.as_str(), "Nat" | "Int" | "Bool" | "Unit"),
            Type::Pair { element } => matches!(element.as_str(), "Nat" | "Int"),
            _ => false,
        };
        if pure {
            Ok(ty)
        } else {
            Err(diagnostic(
                code,
                message,
                start.through(self.previous().span),
            ))
        }
    }

    fn resource_parameter(&mut self) -> Result<Parameter, Diagnostic> {
        let (name, start) = self.binding_name()?;
        self.expect(":")?;
        if ["Nat", "Int", "Bool", "Unit"]
            .iter()
            .any(|kind| self.peek().is(kind))
        {
            // A scalar name can also begin an indexed path such as `Nat::T<A>`.
            let ty = self.resource_pure_type("E_TYPE", RESOURCE_PARAMETER_TYPES)?;
            return Ok(Parameter::Value {
                name,
                ty,
                span: start.through(self.previous().span),
            });
        }
        if self.peek().is("Owned") {
            let ty = self.resource_owned()?;
            return Ok(Parameter::Owned {
                name,
                ty,
                span: start.through(self.previous().span),
            });
        }
        if self.consume("RuntimeSpace") {
            self.expect("<")?;
            let implementation = self.type_path()?;
            self.expect(",")?;
            let dimension = self.runtime_extent()?;
            self.expect(">")?;
            return Ok(Parameter::RuntimeSpace {
                name,
                implementation,
                dimension,
                span: start.through(self.previous().span),
            });
        }
        if self.consume("RuntimeBasis") {
            self.expect("<")?;
            let space = self.binding_name()?.0;
            self.expect(">")?;
            return Ok(Parameter::RuntimeBasis {
                name,
                space,
                span: start.through(self.previous().span),
            });
        }
        if self.consume("RuntimeMap") {
            self.expect("<")?;
            let source = self.binding_name()?.0;
            self.expect(",")?;
            let target = self.binding_name()?.0;
            self.expect(",")?;
            let access = self.runtime_access()?;
            self.expect(">")?;
            let initializes = self.consume("initializes");
            return Ok(Parameter::RuntimeMap {
                name,
                source,
                target,
                access,
                initializes,
                span: start.through(self.previous().span),
            });
        }
        if self.consume("Space") {
            self.expect("<")?;
            let implementation = self.type_path()?;
            self.expect(",")?;
            let dimension = self.resource_number()?;
            self.expect(">")?;
            return Ok(Parameter::Space {
                name,
                implementation,
                dimension,
                span: start.through(self.previous().span),
            });
        }
        if self.consume("Basis") {
            self.expect("<")?;
            let (space, _) = self.binding_name()?;
            self.expect(">")?;
            return Ok(Parameter::Basis {
                name,
                space,
                span: start.through(self.previous().span),
            });
        }
        if self.peek().is("DualSpace") || self.peek().is("Involution") {
            let kind = self.advance();
            self.expect("<")?;
            let parent = self.binding_name()?.0;
            self.expect(">")?;
            let span = start.through(self.previous().span);
            return Ok(if kind.is("DualSpace") {
                Parameter::DualSpace { name, parent, span }
            } else {
                Parameter::Involution {
                    name,
                    space: parent,
                    span,
                }
            });
        }
        if [
            "ConjugateSpace",
            "DerivedBasis",
            "Metric",
            "OrthonormalMetric",
        ]
        .iter()
        .any(|kind| self.peek().is(kind))
        {
            let kind = self.advance();
            self.expect("<")?;
            let first = self.binding_name()?.0;
            self.expect(",")?;
            let second = self.binding_name()?.0;
            self.expect(">")?;
            let span = start.through(self.previous().span);
            return Ok(if kind.is("ConjugateSpace") {
                Parameter::ConjugateSpace {
                    name,
                    parent: first,
                    involution: second,
                    span,
                }
            } else if kind.is("DerivedBasis") {
                Parameter::DerivedBasis {
                    name,
                    parent: first,
                    space: second,
                    span,
                }
            } else {
                Parameter::Metric {
                    name,
                    basis: first,
                    involution: second,
                    orthonormal: kind.is("OrthonormalMetric"),
                    span,
                }
            });
        }
        if self.consume("OwnedMapTo") {
            self.expect("<")?;
            let source = self.name()?.0;
            self.expect(",")?;
            let dimension = self.resource_number()?;
            self.expect(">")?;
            return Ok(Parameter::OwnedMapTo {
                name,
                source,
                dimension,
                span: start.through(self.previous().span),
            });
        }
        if self.consume("OwnedMap") {
            self.expect("<")?;
            let source = self.name()?.0;
            self.expect(",")?;
            let target = self.name()?.0;
            self.expect(">")?;
            return Ok(Parameter::OwnedMap {
                name,
                source,
                target,
                span: start.through(self.previous().span),
            });
        }
        let vector_access = if self.consume("ReadVector") {
            Some(Access::Read)
        } else if self.consume("WriteVector") {
            Some(Access::Write)
        } else if self.consume("ReadWriteVector") {
            Some(Access::ReadWrite)
        } else {
            None
        };
        if let Some(access) = vector_access {
            self.expect("<")?;
            let basis = self.binding_name()?.0;
            self.expect(">")?;
            let initializes = self.consume("initializes");
            return Ok(Parameter::Vector {
                name,
                basis,
                access,
                initializes,
                span: start.through(self.previous().span),
            });
        }
        let map_access = if self.consume("ReadMap") {
            Some(Access::Read)
        } else if self.consume("WriteMap") {
            Some(Access::Write)
        } else if self.consume("ReadWriteMap") {
            Some(Access::ReadWrite)
        } else {
            None
        };
        if let Some(access) = map_access {
            self.expect("<")?;
            let (source, _) = self.binding_name()?;
            self.expect(",")?;
            let (target, _) = self.binding_name()?;
            self.expect(">")?;
            let initializes = self.consume("initializes");
            return Ok(Parameter::Map {
                name,
                source,
                target,
                access,
                initializes,
                span: start.through(self.previous().span),
            });
        }
        let access = if self.consume("Read") {
            Access::Read
        } else if self.consume("Write") {
            Access::Write
        } else if self.consume("ReadWrite") {
            Access::ReadWrite
        } else {
            return Err(diagnostic(
                "E_TYPE",
                RESOURCE_PARAMETER_TYPES,
                self.peek().span,
            ));
        };
        self.expect("<")?;
        let scalar = self.resource_scalar()?;
        self.expect(",")?;
        let rows = self.resource_number()?;
        self.expect(",")?;
        let columns = self.resource_number()?;
        self.expect(">")?;
        let initializes = self.consume("initializes");
        Ok(Parameter::Borrowed {
            name,
            scalar,
            rows,
            columns,
            access,
            initializes,
            span: start.through(self.previous().span),
        })
    }

    fn resource_literal(&mut self) -> Result<Literal, Diagnostic> {
        let token = self.advance();
        let name = match &token.kind {
            TokenKind::Name(name) => name.as_str(),
            _ => "",
        };
        let (scalar, exact) = match name {
            "f64" => (Scalar::F64, true),
            "f64_bits" => (Scalar::F64, false),
            "complex" => (Scalar::ComplexF64, true),
            "complex_bits" => (Scalar::ComplexF64, false),
            "f32" => (Scalar::F32, true),
            "f32_bits" => (Scalar::F32, false),
            "complex32" => (Scalar::ComplexF32, true),
            "complex32_bits" => (Scalar::ComplexF32, false),
            _ => {
                return Err(diagnostic(
                    "E_TYPE",
                    "expected a real or complex resource literal with explicit precision",
                    token.span,
                ));
            }
        };
        self.expect("(")?;
        let value = match scalar {
            Scalar::F32 => Literal::F32 {
                bits: self.resource_payload32(exact, scalar)?,
            },
            Scalar::F64 => Literal::F64 {
                bits: self.resource_payload_number(exact, scalar)?,
            },
            Scalar::ComplexF32 => {
                let real = self.resource_payload32(exact, scalar)?;
                self.expect(",")?;
                Literal::ComplexF32 {
                    real,
                    imaginary: self.resource_payload32(exact, scalar)?,
                }
            }
            Scalar::ComplexF64 => {
                let real = self.resource_payload_number(exact, scalar)?;
                self.expect(",")?;
                Literal::ComplexF64 {
                    real,
                    imaginary: self.resource_payload_number(exact, scalar)?,
                }
            }
        };
        self.expect(")")?;
        Ok(value)
    }

    fn resource_payload32(&mut self, exact: bool, scalar: Scalar) -> Result<u32, Diagnostic> {
        let start = self.peek().span;
        let payload = self.resource_payload_number(exact, scalar)?;
        u32::try_from(payload).map_err(|_| {
            diagnostic(
                "E_RESOURCE_LITERAL",
                "binary32 payload exceeds 32 bits",
                start.through(self.previous().span),
            )
        })
    }

    fn resource_payload_number(&mut self, exact: bool, scalar: Scalar) -> Result<u64, Diagnostic> {
        if !exact {
            return self.resource_number();
        }
        let start = self.peek().span;
        let negative = self.consume("-");
        if !negative {
            self.consume("+");
        }
        let token = self.advance();
        let span = start.through(token.span);
        let text = match token.kind {
            TokenKind::Number(text) | TokenKind::Floating(text) => text,
            _ => {
                return Err(diagnostic(
                    "E_RESOURCE_LITERAL",
                    "expected an exact finite decimal or hex literal; NaN, infinity and signed zero require explicit bits",
                    span,
                ));
            }
        };
        exact_float::payload_bits(&text, negative, scalar)
            .map_err(|message| diagnostic("E_RESOURCE_LITERAL", message, span))
    }

    // Call arguments refer to existing resources.
    fn resource_names(&mut self) -> Result<Vec<String>, Diagnostic> {
        self.delimited_list("(", ")", |p| Ok(p.name()?.0))
    }

    // Call results introduce resources, so they obey binding-name rules.
    fn resource_binders(&mut self) -> Result<Vec<String>, Diagnostic> {
        self.delimited_list("(", ")", |p| Ok(p.binding_name()?.0))
    }

    fn runtime_action(&mut self) -> Result<RuntimeAction, Diagnostic> {
        if self.consume("runtime_allocate") {
            let owner = self.binding_name()?.0;
            self.expect(":")?;
            let scalar = self.resource_scalar()?;
            self.expect("[")?;
            let elements = self.runtime_extent()?;
            self.expect("]")?;
            let layout = self.runtime_layout()?;
            return Ok(RuntimeAction::Allocate {
                owner,
                scalar,
                elements,
                layout,
            });
        }
        if self.consume("runtime_move") {
            let source = self.name()?.0;
            self.expect("->")?;
            let target = self.binding_name()?.0;
            return Ok(RuntimeAction::Move { source, target });
        }
        if self.consume("runtime_borrow") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            let access = self.runtime_access()?;
            self.expect("(")?;
            let source = self.name()?.0;
            self.expect(")")?;
            return Ok(RuntimeAction::Borrow {
                name,
                source,
                access,
            });
        }
        let operation = self.name()?.0;
        self.expect("(")?;
        let loan = self.name()?.0;
        let action = match operation.as_str() {
            "runtime_drop" => RuntimeAction::Drop { owner: loan },
            "runtime_release" => RuntimeAction::Release { loan },
            "runtime_fill" => {
                self.expect(",")?;
                RuntimeAction::Fill {
                    loan,
                    value: self.resource_literal()?,
                }
            }
            "runtime_expect" => {
                self.expect(",")?;
                let row = self.resource_number()?;
                self.expect(",")?;
                let column = self.resource_number()?;
                self.expect(",")?;
                RuntimeAction::Expect {
                    loan,
                    row,
                    column,
                    value: self.resource_literal()?,
                }
            }
            _ => {
                return Err(diagnostic(
                    "E_PARSE",
                    "unknown runtime resource operation",
                    self.previous().span,
                ));
            }
        };
        self.expect(")")?;
        Ok(action)
    }

    fn runtime_numerical(&mut self) -> Result<RuntimeNumerical, Diagnostic> {
        if self.consume("runtime_space") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            self.expect("linear")?;
            self.expect("(")?;
            let implementation = self.type_path()?;
            self.expect(",")?;
            let dimension = self.runtime_extent()?;
            self.expect(")")?;
            return Ok(RuntimeNumerical::Space {
                name,
                implementation,
                dimension,
            });
        }
        if self.consume("runtime_basis") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            self.expect("basis")?;
            self.expect("(")?;
            let space = self.name()?.0;
            self.expect(")")?;
            return Ok(RuntimeNumerical::Basis { name, space });
        }
        if self.consume("runtime_map") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            self.expect("view")?;
            self.expect("(")?;
            let loan = self.name()?.0;
            self.expect(",")?;
            let source = self.name()?.0;
            self.expect(",")?;
            let target = self.name()?.0;
            self.expect(")")?;
            return Ok(RuntimeNumerical::Map {
                name,
                loan,
                source,
                target,
            });
        }
        self.expect("runtime_gemm")?;
        self.expect("(")?;
        let left = self.name()?.0;
        self.expect(",")?;
        let right = self.name()?.0;
        self.expect(",")?;
        let output = self.name()?.0;
        self.expect(",")?;
        let mode = if self.consume("overwrite") {
            GemmMode::Overwrite
        } else if self.consume("accumulate") {
            GemmMode::Accumulate
        } else {
            return Err(diagnostic(
                "E_NUMERICAL_TYPE",
                "runtime GEMM requires overwrite or accumulate",
                self.peek().span,
            ));
        };
        self.expect(",")?;
        self.expect("NativeFast")?;
        let (alpha, beta) = self.gemm_coefficients("runtime GEMM")?;
        self.expect(")")?;
        Ok(RuntimeNumerical::Gemm {
            left,
            right,
            output,
            mode,
            policy: NumericalPolicy::NativeFast,
            alpha,
            beta,
        })
    }

    fn resource_action(&mut self) -> Result<Action, Diagnostic> {
        if self.consume("allocate") {
            let owner = self.binding_name()?.0;
            self.expect(":")?;
            let scalar = self.resource_scalar()?;
            self.expect("[")?;
            let elements = self.resource_number()?;
            self.expect("]")?;
            return Ok(Action::Allocate {
                owner,
                scalar,
                elements,
            });
        }
        if self.consume("move") {
            let source = self.name()?.0;
            self.expect("->")?;
            let target = self.binding_name()?.0;
            return Ok(Action::Move { source, target });
        }
        let operation = self.name()?.0;
        self.expect("(")?;
        let loan = self.name()?.0;
        let action = match operation.as_str() {
            "drop" => Action::Drop { owner: loan },
            "release" => Action::Release { loan },
            "transpose" => Action::Transpose { loan },
            "fill" => {
                self.expect(",")?;
                Action::Fill {
                    loan,
                    value: self.resource_literal()?,
                }
            }
            "copy" => {
                self.expect(",")?;
                Action::Copy {
                    source: loan,
                    target: self.name()?.0,
                }
            }
            "store" | "expect" => {
                self.expect(",")?;
                let row = self.resource_number()?;
                self.expect(",")?;
                let column = self.resource_number()?;
                self.expect(",")?;
                let value = self.resource_literal()?;
                if operation == "store" {
                    Action::Store {
                        loan,
                        row,
                        column,
                        value,
                    }
                } else {
                    Action::Expect {
                        loan,
                        row,
                        column,
                        value,
                    }
                }
            }
            _ => {
                return Err(diagnostic(
                    "E_PARSE",
                    "unknown resource operation",
                    self.previous().span,
                ));
            }
        };
        self.expect(")")?;
        Ok(action)
    }

    fn resource_borrow(&mut self) -> Result<crate::storage::source::Statement, Diagnostic> {
        use crate::storage::source::Statement;
        let start = self.expect("borrow")?.span;
        let name = self.binding_name()?.0;
        self.expect("=")?;
        let access = self.access_mode("E_TYPE", "borrow")?;
        self.expect("(")?;
        let source = self.name()?.0;
        let layout = if self.consume(",") {
            Some(self.resource_layout()?)
        } else {
            None
        };
        self.expect(")")?;
        self.expect(";")?;
        let span = start.through(self.previous().span);
        Ok(match layout {
            Some(layout) => Statement::Action {
                action: Action::Borrow {
                    name,
                    source,
                    layout,
                    access,
                },
                span,
            },
            None => Statement::Numerical {
                operation: Numerical::BorrowOwned {
                    name,
                    owner: source,
                    access,
                },
                span,
            },
        })
    }

    fn numerical_coefficient(&mut self) -> Result<Coefficient<String>, Diagnostic> {
        if self.consume("coefficient") {
            self.expect("(")?;
            let loan = self.name()?.0;
            self.expect(")")?;
            Ok(Coefficient::Loan { loan })
        } else {
            Ok(Coefficient::Literal {
                value: self.resource_literal()?,
            })
        }
    }

    // Static GEMM/evaluation and runtime GEMM accept the same optional
    // `, alpha = …` / `, beta = …` suffix, each at most once.
    fn gemm_coefficients(&mut self, subject: &str) -> Result<GemmCoefficients, Diagnostic> {
        let mut alpha = None;
        let mut beta = None;
        while self.consume(",") {
            let coefficient = if self.consume("alpha") {
                &mut alpha
            } else if self.consume("beta") {
                &mut beta
            } else {
                return Err(diagnostic(
                    "E_NUMERICAL_TYPE",
                    "expected alpha or beta coefficient",
                    self.peek().span,
                ));
            };
            if coefficient.is_some() {
                return Err(diagnostic(
                    "E_DUPLICATE",
                    format!("{subject} coefficient is specified twice"),
                    self.previous().span,
                ));
            }
            self.expect("=")?;
            *coefficient = Some(self.numerical_coefficient()?);
        }
        Ok((alpha, beta))
    }

    fn numerical_operation(&mut self) -> Result<Numerical, Diagnostic> {
        if self.consume("unpack") {
            let package = self.name()?.0;
            self.expect("as")?;
            self.expect("(")?;
            let space = self.binding_name()?.0;
            self.expect(",")?;
            let basis = self.binding_name()?.0;
            self.expect(",")?;
            let owner = self.binding_name()?.0;
            self.expect(")")?;
            return Ok(Numerical::UnpackMap {
                package,
                space,
                basis,
                owner,
            });
        }
        if self.consume("space") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            if self.peek().is("dual") || self.peek().is("conjugate") {
                let kind = self.advance();
                self.expect("(")?;
                let parent = self.name()?.0;
                let operation = if kind.is("dual") {
                    Numerical::DualSpace { name, parent }
                } else {
                    self.expect(",")?;
                    Numerical::ConjugateSpace {
                        name,
                        parent,
                        involution: self.name()?.0,
                    }
                };
                self.expect(")")?;
                return Ok(operation);
            }
            self.expect("linear")?;
            self.expect("(")?;
            let implementation = self.type_path()?;
            self.expect(",")?;
            let dimension = self.resource_number()?;
            self.expect(")")?;
            return Ok(Numerical::Space {
                name,
                implementation,
                dimension,
            });
        }
        if self.consume("basis") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            if self.consume("derived") {
                self.expect("(")?;
                let parent = self.name()?.0;
                self.expect(",")?;
                let space = self.name()?.0;
                self.expect(")")?;
                return Ok(Numerical::DerivedBasis {
                    name,
                    parent,
                    space,
                });
            }
            self.expect("basis")?;
            self.expect("(")?;
            let space = self.name()?.0;
            self.expect(")")?;
            return Ok(Numerical::Basis { name, space });
        }
        if self.consume("involution") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            self.expect("canonical")?;
            self.expect("(")?;
            let space = self.name()?.0;
            self.expect(")")?;
            return Ok(Numerical::Involution { name, space });
        }
        if self.consume("metric") {
            let start = self.previous().span;
            let name = self.binding_name()?.0;
            self.expect("=")?;
            let kind = self.advance();
            if !["orthonormal", "scaled_identity", "diagonal"]
                .iter()
                .any(|s| kind.is(s))
            {
                return Err(diagnostic(
                    "E_PARSE",
                    "metric requires orthonormal, scaled_identity or diagonal data",
                    kind.span,
                ));
            }
            self.expect("(")?;
            let basis = self.name()?.0;
            self.expect(",")?;
            let involution = self.name()?.0;
            let gram = if kind.is("orthonormal") {
                Gram::Identity
            } else {
                self.expect(",")?;
                if kind.is("scaled_identity") {
                    Gram::ScaledIdentity {
                        entry: self.gram_integer()?,
                    }
                } else {
                    let entries = self.delimited_list("[", "]", Self::gram_integer)?;
                    if entries.len() > MAX_DIAGONAL_ENTRIES {
                        return Err(diagnostic(
                            "E_LIMIT",
                            format!(
                                "diagonal metric exceeds the limit of {MAX_DIAGONAL_ENTRIES} entries"
                            ),
                            start.through(self.previous().span),
                        ));
                    }
                    Gram::Diagonal { entries }
                }
            };
            self.expect(")")?;
            return Ok(Numerical::Metric {
                name,
                basis,
                involution,
                gram,
            });
        }
        if self.consume("vector") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            let conjugate = self.consume("conjugate");
            if !conjugate {
                self.expect("view")?;
            }
            self.expect("(")?;
            let parent = self.name()?.0;
            self.expect(",")?;
            let basis = self.name()?.0;
            let operation = if conjugate {
                self.expect(",")?;
                Numerical::ConjugateVector {
                    name,
                    parent,
                    basis,
                    involution: self.name()?.0,
                }
            } else {
                Numerical::Vector {
                    name,
                    loan: parent,
                    basis,
                }
            };
            self.expect(")")?;
            return Ok(operation);
        }
        if self.consume("map") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            if ["dual", "conjugate", "adjoint"]
                .iter()
                .any(|s| self.peek().is(s))
            {
                let kind = self.advance();
                self.expect("(")?;
                let parent = self.name()?.0;
                self.expect(",")?;
                let first = self.name()?.0;
                self.expect(",")?;
                let second = self.name()?.0;
                let operation = if kind.is("dual") {
                    Transform::Dual {
                        source: first,
                        target: second,
                    }
                } else if kind.is("adjoint") {
                    Transform::Adjoint {
                        source_metric: first,
                        target_metric: second,
                    }
                } else {
                    self.expect(",")?;
                    Transform::Conjugate {
                        source: first,
                        target: second,
                        involution: self.name()?.0,
                    }
                };
                self.expect(")")?;
                return Ok(Numerical::Transform {
                    name,
                    parent,
                    operation,
                });
            }
            if self.consume("pack") {
                self.expect("(")?;
                let owner = self.name()?.0;
                self.expect(")")?;
                return Ok(Numerical::PackMap { name, owner });
            }
            if self.consume("owned") {
                self.expect("(")?;
                let owner = self.name()?.0;
                self.expect(",")?;
                let layout = self.resource_layout()?;
                self.expect(",")?;
                let source = self.name()?.0;
                self.expect(",")?;
                let target = self.name()?.0;
                self.expect(")")?;
                return Ok(Numerical::OwnedMap {
                    name,
                    owner,
                    layout,
                    source,
                    target,
                });
            }
            self.expect("view")?;
            self.expect("(")?;
            let loan = self.name()?.0;
            self.expect(",")?;
            let source = self.name()?.0;
            if self.consume(")") {
                return Ok(Numerical::OwnedView {
                    name,
                    loan,
                    owner: source,
                });
            }
            self.expect(",")?;
            let target = self.name()?.0;
            self.expect(")")?;
            return Ok(Numerical::Map {
                name,
                loan,
                source,
                target,
            });
        }
        if self.consume("adjoint_into") {
            self.expect("(")?;
            let input = self.name()?.0;
            self.expect(",")?;
            let output = self.name()?.0;
            self.expect(",")?;
            let source_metric = self.name()?.0;
            self.expect(",")?;
            let target_metric = self.name()?.0;
            self.expect(",")?;
            self.expect("NativeFast")?;
            self.expect(")")?;
            return Ok(Numerical::AdjointInto {
                input,
                output,
                source_metric,
                target_metric,
                policy: NumericalPolicy::NativeFast,
            });
        }
        if self.consume("hermitian_diagonal") {
            self.expect("(")?;
            let left = self.name()?.0;
            self.expect(",")?;
            let right = self.name()?.0;
            self.expect(",")?;
            let output = self.name()?.0;
            self.expect(",")?;
            let metric = self.name()?.0;
            self.expect(",")?;
            self.expect("scratch")?;
            self.expect("(")?;
            let scratch = self.name()?.0;
            self.expect(",")?;
            let layout = self.resource_layout()?;
            self.expect(")")?;
            self.expect(",")?;
            self.expect("overwrite")?;
            self.expect(",")?;
            self.expect("NativeFast")?;
            self.expect(")")?;
            return Ok(Numerical::HermitianDiagonal {
                left,
                right,
                output,
                metric,
                scratch,
                layout,
                policy: NumericalPolicy::NativeFast,
            });
        }
        let evaluation = if self.consume("evaluate") {
            Some(false)
        } else if self.consume("hermitian") {
            Some(true)
        } else {
            self.expect("gemm")?;
            None
        };
        self.expect("(")?;
        let left = self.name()?.0;
        self.expect(",")?;
        let right = self.name()?.0;
        self.expect(",")?;
        let output = self.name()?.0;
        self.expect(",")?;
        let operation = match evaluation {
            Some(true) => {
                let metric = self.name()?.0;
                self.expect(",")?;
                Some(Evaluation::Hermitian { metric })
            }
            Some(false) => Some(Evaluation::Dual),
            None => None,
        };
        let mode = if self.consume("overwrite") {
            GemmMode::Overwrite
        } else if self.consume("accumulate") {
            GemmMode::Accumulate
        } else {
            return Err(diagnostic(
                "E_NUMERICAL_TYPE",
                "GEMM requires overwrite or accumulate",
                self.peek().span,
            ));
        };
        self.expect(",")?;
        self.expect("NativeFast")?;
        let (alpha, beta) = self.gemm_coefficients("GEMM")?;
        self.expect(")")?;
        if let Some(operation) = operation {
            return Ok(Numerical::Evaluate {
                left,
                right,
                output,
                operation,
                mode,
                policy: NumericalPolicy::NativeFast,
                alpha,
                beta,
            });
        }
        Ok(Numerical::Gemm {
            left,
            right,
            output,
            mode,
            policy: NumericalPolicy::NativeFast,
            alpha,
            beta,
        })
    }

    fn tensor_operation(&mut self) -> Result<crate::storage::source::Tensor, Diagnostic> {
        use crate::storage::source::{Tensor, TensorGrouping};
        if self.consume("tensor") {
            let start = self.previous().span;
            let name = self.binding_name()?.0;
            self.expect("=")?;
            let rank = if self.consume("view1") {
                1
            } else if self.consume("view2") {
                2
            } else {
                self.expect("view3")?;
                3
            };
            self.expect("(")?;
            let loan = self.name()?.0;
            let mut axes = Vec::with_capacity(rank);
            for _ in 0..rank {
                self.expect(",")?;
                axes.push(self.name()?.0);
            }
            let grouping = if rank == 1 || (rank == 2 && self.peek().is(")")) {
                TensorGrouping {
                    order: (0..rank as u64).collect(),
                    split: 1,
                }
            } else {
                self.expect(",")?;
                self.expect("axes")?;
                let order = self.delimited_list("(", ")", Self::resource_number)?;
                if order.len() != rank {
                    return Err(diagnostic(
                        "E_TENSOR",
                        "grouping order must contain exactly the declared number of axes",
                        self.previous().span,
                    ));
                }
                // The decoder bounds every axis number by the largest rank,
                // for `view2` too. The kernel checks the permutation.
                if let Some(axis) = order.iter().find(|&&axis| axis >= MAX_TENSOR_AXES) {
                    return Err(diagnostic(
                        "E_TENSOR",
                        format!(
                            "grouping names axis {axis}; a tensor has at most three axes, numbered from 0"
                        ),
                        start.through(self.previous().span),
                    ));
                }
                self.expect(",")?;
                TensorGrouping {
                    order,
                    split: self.resource_number()?,
                }
            };
            self.expect(")")?;
            Ok(Tensor::View {
                name,
                loan,
                axes,
                grouping,
            })
        } else if self.consume("cache") {
            let name = self.binding_name()?.0;
            self.expect("=")?;
            self.expect("pack3")?;
            self.expect("(")?;
            let source = self.name()?.0;
            self.expect(",")?;
            let target = self.name()?.0;
            self.expect(")")?;
            Ok(Tensor::CachedPack {
                name,
                source,
                target,
            })
        } else if self.consume("contract3_cached") {
            self.expect("(")?;
            let cache = self.name()?.0;
            self.expect(",")?;
            let left = self.name()?.0;
            self.expect(",")?;
            let right = self.name()?.0;
            self.expect(",")?;
            let output = self.name()?.0;
            self.expect(",")?;
            self.expect("NativeFast")?;
            self.expect(")")?;
            Ok(Tensor::CachedContract3 {
                cache,
                left,
                right,
                output,
                policy: NumericalPolicy::NativeFast,
            })
        } else if self.consume("pack3") {
            self.expect("(")?;
            let source = self.name()?.0;
            self.expect(",")?;
            let target = self.name()?.0;
            self.expect(")")?;
            Ok(Tensor::Pack { source, target })
        } else {
            self.expect("contract3")?;
            self.expect("(")?;
            let left = self.name()?.0;
            self.expect(",")?;
            let right = self.name()?.0;
            self.expect(",")?;
            let output = self.name()?.0;
            self.expect(",")?;
            self.expect("NativeFast")?;
            self.expect(")")?;
            Ok(Tensor::Contract3 {
                left,
                right,
                output,
                policy: NumericalPolicy::NativeFast,
            })
        }
    }

    fn network_port(&mut self) -> Result<crate::storage::source::NetworkPort, Diagnostic> {
        use crate::storage::source::{NetworkPort, PortRole};
        let occurrence = self.binding_name()?.0;
        self.expect(".")?;
        let role = if self.consume("input") {
            PortRole::Input
        } else if self.consume("output") {
            PortRole::Output
        } else {
            return Err(diagnostic(
                "E_NETWORK",
                "expected input (dual) or output (vector) port",
                self.peek().span,
            ));
        };
        Ok(NetworkPort { occurrence, role })
    }

    fn network_statement(&mut self) -> Result<crate::storage::source::Statement, Diagnostic> {
        use crate::storage::source::{NetworkEdge, NetworkGraph, Occurrence, Statement};
        let start = self.expect("contract")?.span;
        self.expect("(")?;
        let output = self.name()?.0;
        self.expect(",")?;
        self.expect("NativeFast")?;
        self.expect(")")?;
        self.expect("{")?;
        let mut graph = NetworkGraph {
            occurrences: vec![],
            edges: vec![],
            inputs: vec![],
            outputs: vec![],
        };
        let mut count = 0;
        while !self.consume("}") {
            // Fixed profile: at most two occurrences, one edge, two boundaries.
            count += 1;
            if count > 5 {
                return Err(diagnostic(
                    "E_NETWORK",
                    "two-map network exceeds five declarations",
                    self.peek().span,
                ));
            }
            if self.consume("occurrence") {
                let name = self.binding_name()?.0;
                self.expect("=")?;
                let value = self.name()?.0;
                graph.occurrences.push(Occurrence { name, value });
            } else if self.consume("edge") {
                self.expect("(")?;
                let dual = self.network_port()?;
                self.expect(",")?;
                let primal = self.network_port()?;
                self.expect(")")?;
                graph.edges.push(NetworkEdge { dual, primal });
            } else if self.peek().is("input") || self.peek().is("output") {
                let input = self.advance().is("input");
                self.expect("(")?;
                let port = self.network_port()?;
                self.expect(")")?;
                if input {
                    graph.inputs.push(port);
                } else {
                    graph.outputs.push(port);
                }
            } else {
                return Err(diagnostic(
                    "E_NETWORK",
                    "expected occurrence, edge, input or output boundary",
                    self.peek().span,
                ));
            }
            self.expect(";")?;
        }
        if graph.occurrences.len() != 2
            || graph.edges.len() != 1
            || graph.inputs.len() != 1
            || graph.outputs.len() != 1
        {
            return Err(diagnostic(
                "E_NETWORK",
                "two-map network requires two occurrences, one edge and explicit input/output boundaries",
                start.through(self.previous().span),
            ));
        }
        Ok(Statement::Network {
            graph,
            output,
            policy: NumericalPolicy::NativeFast,
            span: start.through(self.previous().span),
        })
    }

    fn tree_port(&mut self) -> Result<crate::storage::source::TreePort, Diagnostic> {
        let (occurrence, start) = self.name()?;
        self.expect("[")?;
        let axis = self.resource_number()?;
        self.expect("]")?;
        if axis >= MAX_TENSOR_AXES {
            return Err(diagnostic(
                "E_TENSOR_TREE",
                format!("port names axis {axis}; a tensor has at most three axes, numbered from 0"),
                start.through(self.previous().span),
            ));
        }
        Ok(crate::storage::source::TreePort { occurrence, axis })
    }

    fn tree_statement(&mut self) -> Result<crate::storage::source::Statement, Diagnostic> {
        use crate::storage::source::{
            Occurrence, Statement, Tensor, TreeEdge, TreeGraph, TreePlaces, TreeStep,
        };
        let start = self.expect("contract_tree")?.span;
        self.expect("(")?;
        let output = self.name()?.0;
        self.expect(",")?;
        self.expect("NativeFast")?;
        self.expect(")")?;
        self.expect("{")?;
        let mut graph = TreeGraph {
            occurrences: vec![],
            edges: vec![],
            boundary: vec![],
        };
        let mut places = TreePlaces::default();
        let mut count = 0;
        while !self.peek().is("plan") {
            count += 1;
            if count > 128 {
                return Err(diagnostic(
                    "E_TENSOR_TREE",
                    "tree exceeds its finite declaration bound",
                    self.peek().span,
                ));
            }
            let first = self.peek().span;
            if self.consume("occurrence") {
                let name = self.binding_name()?.0;
                self.expect("=")?;
                graph.occurrences.push(Occurrence {
                    name,
                    value: self.name()?.0,
                });
                places.occurrences.push(first.through(self.previous().span));
            } else if self.consume("edge") {
                let name = self.binding_name()?.0;
                self.expect("=")?;
                self.expect("(")?;
                let dual = self.tree_port()?;
                self.expect(",")?;
                let primal = self.tree_port()?;
                self.expect(")")?;
                graph.edges.push(TreeEdge { name, dual, primal });
                places.edges.push(first.through(self.previous().span));
            } else if self.consume("boundary") {
                for (port, span) in self.delimited_list("(", ")", |parser| {
                    let first = parser.peek().span;
                    let port = parser.tree_port()?;
                    Ok((port, first.through(parser.previous().span)))
                })? {
                    graph.boundary.push(port);
                    places.boundary.push(span);
                }
            } else {
                return Err(diagnostic(
                    "E_TENSOR_TREE",
                    "expected occurrence, named edge, ordered boundary or explicit plan",
                    self.peek().span,
                ));
            }
            self.expect(";")?;
        }
        if !(2..=64).contains(&graph.occurrences.len())
            || graph.edges.len() + 1 != graph.occurrences.len()
            || !(1..=3).contains(&graph.boundary.len())
        {
            return Err(diagnostic(
                "E_TENSOR_TREE",
                "tree requires two to sixty-four occurrences, n-1 edges and a boundary of rank one to three",
                start,
            ));
        }
        self.expect("plan")?;
        self.expect("{")?;
        let mut plan = vec![];
        while !self.consume("}") {
            if plan.len() >= 1024 {
                return Err(diagnostic(
                    "E_TENSOR_TREE",
                    "tree plan exceeds 1024 explicit steps",
                    self.peek().span,
                ));
            }
            let first = self.peek().span;
            let step = if self.peek().is("borrow") {
                let statement = self.resource_borrow()?;
                match statement {
                    Statement::Action { action, .. } => {
                        plan.push(TreeStep::Action { action });
                        places.plan.push(first.through(self.previous().span));
                        continue;
                    }
                    _ => {
                        return Err(diagnostic(
                            "E_TENSOR_TREE",
                            "tree loans use explicit raw storage sources and layouts",
                            self.previous().span,
                        ));
                    }
                }
            } else if self.peek().is("release") {
                TreeStep::Action {
                    action: self.resource_action()?,
                }
            } else if self.peek().is("tensor") {
                match self.tensor_operation()? {
                    Tensor::View {
                        name,
                        loan,
                        axes,
                        grouping,
                    } => TreeStep::View {
                        name,
                        loan,
                        axes,
                        grouping,
                    },
                    _ => unreachable!("tensor keyword introduces a view"),
                }
            } else if self.consume("regroup") {
                self.expect("(")?;
                let component = self.name()?.0;
                self.expect(",")?;
                let target = self.name()?.0;
                self.expect(")")?;
                TreeStep::Regroup { component, target }
            } else if self.consume("rebind") {
                self.expect("(")?;
                let component = self.name()?.0;
                self.expect(",")?;
                let view = self.name()?.0;
                self.expect(")")?;
                TreeStep::Rebind { component, view }
            } else if self.consume("join") {
                let name = self.binding_name()?.0;
                self.expect("=")?;
                self.expect("(")?;
                let edge = self.name()?.0;
                self.expect(",")?;
                let left = self.name()?.0;
                self.expect(",")?;
                let right = self.name()?.0;
                self.expect(",")?;
                let output = self.name()?.0;
                self.expect(")")?;
                TreeStep::Join {
                    name,
                    edge,
                    left,
                    right,
                    output,
                }
            } else {
                return Err(diagnostic(
                    "E_TENSOR_TREE",
                    "expected explicit borrow/release/view/regroup/rebind/join tree step",
                    self.peek().span,
                ));
            };
            places.plan.push(first.through(self.previous().span));
            self.expect(";")?;
            plan.push(step);
        }
        self.expect("}")?;
        Ok(Statement::Tree {
            graph,
            output,
            policy: NumericalPolicy::NativeFast,
            plan,
            places: Some(places),
            span: start.through(self.previous().span),
        })
    }

    // Like a nested block expression, each resource branch consumes one level
    // of the combined type/expression nesting budget; the body does not.
    fn resource_branch(&mut self) -> Result<Vec<crate::storage::source::Statement>, Diagnostic> {
        if self.nesting >= MAX_PARSE_NESTING {
            return Err(diagnostic(
                "E_LIMIT",
                format!(
                    "resource branch nesting exceeds the supported limit of {MAX_PARSE_NESTING}; branches, types and expressions share this budget"
                ),
                self.peek().span,
            ));
        }
        self.nesting += 1;
        let result = self.resource_statements();
        self.nesting -= 1;
        result
    }

    /// `let r = path::<F64<RR>>(...);` binds a result. A call with
    /// `-> p` writes to a point that the caller has already named.
    fn realization_call(
        &mut self,
        start: Span,
        binding: Option<String>,
    ) -> Result<crate::storage::source::Statement, Diagnostic> {
        let mut callee = self.path_component().map(|(name, span)| TypePath {
            path: vec![name],
            span,
        })?;
        while self.peek().is("::") && !self.second_is("<") {
            self.advance();
            let (name, span) = self.path_component()?;
            callee.path.push(name);
            callee.span = callee.span.through(span);
        }
        let representation = if self.consume("::") {
            self.expect("<")?;
            let rep = self.numerical_representation()?;
            self.type_close()?;
            Some(rep)
        } else {
            None
        };
        if representation.is_none()
            && self.peek().is("(")
            && self
                .tokens
                .get(self.position + 2)
                .is_some_and(|t| t.is("<"))
        {
            self.expect("(")?;
            let representation = self.numerical_representation()?;
            self.expect(",")?;
            let dimension = self.resource_number()?;
            if dimension > crate::limits::MAX_ALGEBRA_GENERATORS as u64 {
                return Err(diagnostic(
                    "E_LIMIT",
                    format!(
                        "an affine chart has at most {} coordinates",
                        crate::limits::MAX_ALGEBRA_GENERATORS
                    ),
                    self.previous().span,
                ));
            }
            self.consume(",");
            self.expect(")")?;
            let end = self.expect(";")?.span;
            let result = binding.ok_or_else(|| {
                diagnostic("E_REALIZATION", "bind the fresh affine to a name", start)
            })?;
            return Ok(crate::storage::source::Statement::AffineRealization {
                callee,
                representation,
                dimension,
                result,
                span: start.through(end),
            });
        }
        let arguments = self.delimited_list("(", ")", Self::type_path)?;
        if arguments.len() > 3 {
            return Err(diagnostic(
                "E_ARITY",
                "a realization operation takes at most three arguments",
                arguments[3].span,
            ));
        }
        let into = binding.is_none();
        let result = match binding {
            Some(result) => result,
            None => {
                self.expect("->")?;
                self.name()?.0
            }
        };
        let end = self.expect(";")?.span;
        Ok(crate::storage::source::Statement::Realization {
            callee,
            representation,
            arguments,
            result,
            into,
            span: start.through(end),
        })
    }

    fn realization_into(&self) -> bool {
        if self.second_is("::") {
            return true;
        }
        self.second_is("(")
            && self.tokens[self.position + 2..]
                .iter()
                .take_while(|token| !token.is(";") && !token.is("}"))
                .position(|token| token.is(")"))
                .and_then(|end| self.tokens.get(self.position + 3 + end))
                .is_some_and(|token| token.is("->"))
    }

    fn resource_statements(
        &mut self,
    ) -> Result<Vec<crate::storage::source::Statement>, Diagnostic> {
        use crate::storage::source::Statement;
        let mut body = Vec::new();
        while !self.peek().is("}") && !self.peek().is("value") {
            let start = self.peek().span;
            if self.macro_invocation() {
                let (name, _) = self.name()?;
                return Err(unsupported_macro(&name, start.through(self.peek().span)));
            }
            let statement = if self.consume("let") {
                let name = self.binding_name()?.0;
                if self.consume("=") {
                    body.push(self.realization_call(start, Some(name))?);
                    continue;
                }
                self.expect(":")?;
                let ty = self.resource_pure_type(
                    "E_RESOURCE_VALUE",
                    "resource values require Nat, Int, Bool or Unit",
                )?;
                self.expect("=")?;
                if self.consume("value") {
                    let body = self.block()?;
                    self.expect(";")?;
                    Statement::Value {
                        name,
                        ty,
                        body,
                        span: start.through(self.previous().span),
                    }
                } else {
                    self.expect("call")?;
                    let callee = self.reference_path()?.0;
                    let arguments = self.resource_names()?;
                    self.expect("->")?;
                    let results = self.resource_binders()?;
                    self.expect(";")?;
                    Statement::CallValue {
                        callee,
                        arguments,
                        results,
                        value: name,
                        ty,
                        span: start.through(self.previous().span),
                    }
                }
            } else if self.realization_into() {
                self.realization_call(start, None)?
            } else if [
                "runtime_allocate",
                "runtime_move",
                "runtime_drop",
                "runtime_borrow",
                "runtime_release",
                "runtime_fill",
                "runtime_expect",
            ]
            .iter()
            .any(|word| self.peek().is(word))
            {
                let action = self.runtime_action()?;
                self.expect(";")?;
                Statement::Runtime {
                    action,
                    span: start.through(self.previous().span),
                }
            } else if [
                "runtime_space",
                "runtime_basis",
                "runtime_map",
                "runtime_gemm",
            ]
            .iter()
            .any(|word| self.peek().is(word))
            {
                let operation = self.runtime_numerical()?;
                self.expect(";")?;
                Statement::RuntimeNumerical {
                    operation,
                    span: start.through(self.previous().span),
                }
            } else if self.peek().is("contract_tree") {
                self.tree_statement()?
            } else if ["tensor", "pack3", "contract3", "cache", "contract3_cached"]
                .iter()
                .any(|word| self.peek().is(word))
            {
                let operation = self.tensor_operation()?;
                self.expect(";")?;
                crate::storage::source::Statement::Tensor {
                    operation,
                    span: start.through(self.previous().span),
                }
            } else if self.peek().is("contract") {
                self.network_statement()?
            } else if self.consume("if") {
                let literal = if self.peek().is("true") || self.peek().is("false") {
                    Some(self.resource_boolean()?)
                } else {
                    None
                };
                let condition = if literal.is_none() {
                    Some(self.name()?.0)
                } else {
                    None
                };
                self.expect("{")?;
                let yes = self.resource_branch()?;
                self.expect("}")?;
                self.expect("else")?;
                self.expect("{")?;
                let no = self.resource_branch()?;
                self.expect("}")?;
                let span = start.through(self.previous().span);
                if let Some(condition) = condition {
                    Statement::BranchValue {
                        condition,
                        yes,
                        no,
                        span,
                    }
                } else {
                    Statement::Branch {
                        condition: literal.expect("literal or named resource condition"),
                        yes,
                        no,
                        span,
                    }
                }
            } else if self.consume("call") {
                let callee = self.reference_path()?.0;
                let arguments = self.resource_names()?;
                self.expect("->")?;
                let results = self.resource_binders()?;
                self.expect(";")?;
                crate::storage::source::Statement::Call {
                    callee,
                    arguments,
                    results,
                    span: start.through(self.previous().span),
                }
            } else if self.peek().is("borrow") {
                self.resource_borrow()?
            } else if [
                "space",
                "basis",
                "map",
                "gemm",
                "involution",
                "metric",
                "vector",
                "evaluate",
                "hermitian",
                "adjoint_into",
                "hermitian_diagonal",
                "unpack",
            ]
            .iter()
            .any(|word| self.peek().is(word))
            {
                let operation = self.numerical_operation()?;
                self.expect(";")?;
                crate::storage::source::Statement::Numerical {
                    operation,
                    span: start.through(self.previous().span),
                }
            } else {
                let action = self.resource_action()?;
                self.expect(";")?;
                crate::storage::source::Statement::Action {
                    action,
                    span: start.through(self.previous().span),
                }
            };
            body.push(statement);
        }
        Ok(body)
    }

    pub(super) fn resource_function(
        &mut self,
    ) -> Result<crate::storage::source::Function, Diagnostic> {
        let start = self.expect("resource")?.span;
        self.expect("fn")?;
        let name = self.binding_name()?.0;
        let parameters = self.delimited_list("(", ")", Self::resource_parameter)?;
        let results = if self.consume("returns") {
            self.delimited_list("(", ")", |p| {
                let name = p.binding_name()?.0;
                p.expect(":")?;
                let ty = if p.consume("OwnedMapTo") {
                    p.expect("<")?;
                    let source = p.name()?.0;
                    p.expect(",")?;
                    let dimension = p.resource_number()?;
                    p.expect(">")?;
                    ResultType::Numerical(NumericalResult::OwnedMapTo { source, dimension })
                } else if p.consume("OwnedMap") {
                    p.expect("<")?;
                    let source = p.name()?.0;
                    p.expect(",")?;
                    let target = p.name()?.0;
                    p.expect(">")?;
                    ResultType::Numerical(NumericalResult::OwnedMap { source, target })
                } else {
                    ResultType::Owned(p.resource_owned()?)
                };
                Ok(crate::storage::source::Result { name, ty })
            })?
        } else {
            Vec::new()
        };
        self.expect("->")?;
        let value_type = self.resource_pure_type(
            "E_TYPE",
            "resource result types require Nat, Int, Bool, Unit, Pair<Nat>, or Pair<Int>",
        )?;
        self.expect("{")?;
        let body = self.resource_statements()?;
        self.expect("value")?;
        let value_body = self.block()?;
        self.expect("}")?;
        let span = start.through(self.previous().span);
        // A body that the decoder does not read is a malformed request for
        // the kernel, which has no place for it. Such a body has more than
        // `MAX_RESOURCE_STATEMENTS` statements, so the frontend reports the
        // limit at the function (#704).
        if !decodable(&body, MAX_RESOURCE_STATEMENTS) {
            return Err(diagnostic(
                "E_RESOURCE_LIMIT",
                format!(
                    "resource function exceeds the limit of {MAX_RESOURCE_STATEMENTS} statements"
                ),
                span,
            ));
        }
        Ok(crate::storage::source::Function {
            name,
            parameters,
            results,
            body,
            value_type,
            value_body,
            span,
        })
    }
}
