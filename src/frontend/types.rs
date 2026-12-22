//! Types and endpoint indices.
use super::*;

impl Parser {
    pub(super) fn ty(&mut self) -> Result<Type, Diagnostic> {
        if self.nesting >= MAX_PARSE_NESTING {
            return Err(self.nesting_limit());
        }
        self.nesting += 1;
        let result = self.ty_inner();
        self.nesting -= 1;
        result
    }

    fn ty_inner(&mut self) -> Result<Type, Diagnostic> {
        if self.peek().is("fn") {
            return Err(diagnostic(
                "E_PARSE",
                "function types use Fn<Input, Output>; fn(...) -> ... introduces a function expression",
                self.advance().span,
            ));
        }
        let (name, span) = self.name()?;
        if self.peek().is("::")
            || name == "Object"
            || !TYPES.contains(&name.as_str()) && self.peek().is("<")
        {
            return self.indexed_type(name, span);
        }
        match name.as_str() {
            "Pair" => {
                self.expect("<")?;
                let (element, element_span) = self.name()?;
                if !matches!(element.as_str(), "Nat" | "Int") {
                    return Err(diagnostic(
                        "E_TYPE",
                        "Pair elements must be Nat or Int",
                        element_span,
                    ));
                }
                self.type_close()?;
                Ok(Type::Pair { element })
            }
            "Fn" => {
                self.expect("<")?;
                let component = |parser: &mut Self| {
                    let start = parser.peek().span;
                    let ty = parser.ty()?;
                    Ok((ty, start.through(parser.previous().span)))
                };
                let params = if self.consume("(") {
                    self.delimited_tail(")", component)?
                } else {
                    vec![component(self)?]
                };
                self.expect(",")?;
                let result = component(self)?;
                let end = self.type_close()?.span;
                // Nested Fn nodes passed this check when parsed. Hom names
                // still resolve in the declaration scope in the kernel.
                let callable = |ty: &Type| match ty {
                    Type::Named { name } => {
                        matches!(name.as_str(), "Nat" | "Int" | "Bool" | "Unit")
                    }
                    Type::FiniteHom { .. } | Type::Function { .. } => true,
                    _ => false,
                };
                let components = params.iter().chain([&result]).enumerate();
                for (index, (ty, component)) in components {
                    if callable(ty) {
                        continue;
                    }
                    let place = if index == params.len() {
                        "the result".to_string()
                    } else {
                        format!("parameter {}", index + 1)
                    };
                    let help = if matches!(ty, Type::Pair { .. }) {
                        "; help: a function with a pair in its signature can be called by name, but not passed as an `Fn` value"
                    } else {
                        ""
                    };
                    return Err(diagnostic(
                        "E_TYPE",
                        format!(
                            "Fn signatures support scalars, finite Hom and recursive Fn types; {place} is `{}`{help}",
                            self.label(*component)
                        ),
                        span.through(end),
                    ));
                }
                Ok(Type::Function {
                    params: params.into_iter().map(|(ty, _)| ty).collect(),
                    return_type: Box::new(result.0),
                })
            }
            "Nat" | "Int" | "Bool" | "Unit" | "Scheme" | "CInfScheme" => Ok(Type::Named { name }),
            "Point" => {
                self.expect("<")?;
                let target = self.index()?;
                self.expect(",")?;
                let source = self.index()?;
                self.type_close()?;
                Ok(Type::Point { target, source })
            }
            "Morphism" => {
                self.expect("<")?;
                let source = self.index()?;
                self.expect(",")?;
                let target = self.index()?;
                self.type_close()?;
                Ok(Type::Morphism { source, target })
            }
            "Pointed" => {
                self.expect("<")?;
                let (setting, _) = self.name()?;
                self.expect(",")?;
                let (base, _) = self.name()?;
                self.type_close()?;
                if !matches!(setting.as_str(), "Scheme" | "CInfScheme")
                    || !matches!(base.as_str(), "QQ" | "CInfReal")
                {
                    return Err(diagnostic(
                        "E_TYPE",
                        "Pointed expects a geometric setting and base, such as Pointed<Scheme, QQ>",
                        span,
                    ));
                }
                Ok(Type::Pointed { setting, base })
            }
            _ => Err(diagnostic(
                "E_UNSUPPORTED",
                format!("type `{name}` is not supported"),
                span,
            )),
        }
    }

    pub(super) fn package_field(&mut self, name: &str) -> Result<(), Diagnostic> {
        if !self.peek().is(name) {
            return Err(diagnostic(
                "E_PARSE",
                "package fields must be written as `scheme`, then `point`",
                self.peek().span,
            ));
        }
        self.advance();
        Ok(())
    }

    fn index(&mut self) -> Result<Index, Diagnostic> {
        let (name, span) = self.name()?;
        if name == "Base" {
            self.expect("(")?;
            let (ring, ring_span) = self.name()?;
            if !matches!(ring.as_str(), "QQ" | "CInfReal") {
                return Err(diagnostic(
                    "E_TYPE",
                    "Base expects QQ or CInfReal",
                    ring_span,
                ));
            }
            self.expect(")")?;
            Ok(Index::Base { ring })
        } else if name.starts_with("__vastitas_") {
            Err(reserved_prefix(span))
        } else if reserved(&name) {
            Err(diagnostic(
                "E_TYPE",
                "an endpoint index must name an object or use Base(QQ)/Base(CInfReal)",
                span,
            ))
        } else {
            Ok(Index::Name { name })
        }
    }
}
