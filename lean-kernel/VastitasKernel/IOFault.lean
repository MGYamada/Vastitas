/-! The constructors of `IOError`, the error of an operation of IO. The
module imports nothing of the kernel, so the values of the indexed language
and the types of Core both read it. -/
namespace VastitasKernel

/-- A constructor of `IOError`, the error of an operation of IO, in the
order of its tag. Both checkers and the runtime read this order. -/
inductive IOFault where
  | unexpectedEof | invalidUtf8 | invalidInteger | outOfRange | readFault | writeFault | os | kind
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

/-- A constructor of `IOError` that holds a value, its part. -/
inductive IOPart where
  | invalidUtf8 | readFault | writeFault | os | kind
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

namespace IOFault

def all : List IOFault :=
  [.unexpectedEof, .invalidUtf8, .invalidInteger, .outOfRange, .readFault, .writeFault, .os, .kind]

/-- The constructor as the source spells it after `IOError::`. -/
def label : IOFault → String
  | .unexpectedEof => "UnexpectedEOF" | .invalidUtf8 => "InvalidUTF8"
  | .invalidInteger => "InvalidInteger" | .outOfRange => "OutOfRange"
  | .readFault => "ReadFault" | .writeFault => "WriteFault" | .os => "Os" | .kind => "Kind"

/-- The constructor in the name of an operation of the runtime. -/
def key : IOFault → String
  | .unexpectedEof => "unexpected_eof" | .invalidUtf8 => "invalid_utf8"
  | .invalidInteger => "invalid_integer" | .outOfRange => "out_of_range"
  | .readFault => "read_fault" | .writeFault => "write_fault" | .os => "os" | .kind => "kind"

/-- The tag of the constructor in the runtime. -/
def tag : IOFault → Nat
  | .unexpectedEof => 0 | .invalidUtf8 => 1 | .invalidInteger => 2 | .outOfRange => 3
  | .readFault => 4 | .writeFault => 5 | .os => 6 | .kind => 7

/-- The constructor by its name in the source. -/
def ofLabel? (name : String) : Option IOFault := all.find? (·.label == name)

/-- The part of the constructor, where it holds a value. -/
def part? : IOFault → Option IOPart
  | .invalidUtf8 => some .invalidUtf8 | .readFault => some .readFault
  | .writeFault => some .writeFault | .os => some .os | .kind => some .kind
  | .unexpectedEof | .invalidInteger | .outOfRange => none

end IOFault

namespace IOPart

def all : List IOPart := [.invalidUtf8, .readFault, .writeFault, .os, .kind]

/-- The constructor that holds the part. -/
def fault : IOPart → IOFault
  | .invalidUtf8 => .invalidUtf8 | .readFault => .readFault | .writeFault => .writeFault
  | .os => .os | .kind => .kind

end IOPart

end VastitasKernel
