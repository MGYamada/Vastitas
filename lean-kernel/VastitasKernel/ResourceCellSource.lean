import VastitasKernel.ResourceStatementSource
import VastitasKernel.ResourceLiteralText
import VastitasKernel.MethodBodyText

set_option autoImplicit false

/-! Match every static or runtime cell operation after storage checking,
including statements in uncalled functions and both arms of resource branches. -/
namespace VastitasKernel.ResourceCellSource
open AssemblyText ResourceSource SourceText ResourceStatementSource

structure Cell where
  operation : String
  loan : String
  coordinates : Option (Nat × Nat)
  payload : Storage.Literal ⊕ Indexed.FunctionSource.Expr

def cell? : Statement → Option (Cell × Span)
  | .write loan indices value s =>
    some (⟨if indices.isSome then "store" else "fill", loan, indices, .inr value⟩, s)
  | .action (.fill loan v) s => some (⟨"fill", loan, none, .inl v⟩, s)
  | .action (.store loan r c v) s => some (⟨"store", loan, some (r,c), .inl v⟩, s)
  | .action (.expect loan r c v) s => some (⟨"expect", loan, some (r,c), .inl v⟩, s)
  | .runtime (.fill loan v) s => some (⟨"runtime_fill", loan, none, .inl v⟩, s)
  | .runtime (.expect loan r c v) s => some (⟨"runtime_expect", loan, some (r,c), .inl v⟩, s)
  | _ => none

def replay (f : File) (site : ResourceStatementSite) (cell : Cell) (span : Span) : Except Diagnostic Token := do
  let parser : Parser Unit := do
    token (.ident cell.operation)
    token (.punctuation '(')
    token (.ident cell.loan)
    token (.punctuation ',')
    if let some (r,c) := cell.coordinates then
      consume fun f p => ResourceLiteralText.expectNat f p r
      token (.punctuation ',')
      consume fun f p => ResourceLiteralText.expectNat f p c
      token (.punctuation ',')
    consume fun f p =>
      match cell.payload with
      | .inl literal => ResourceLiteralText.check f p literal
      | .inr expression => MethodBodyText.checkPayload f p expression
    token (.punctuation ')')
  runStatement parser f site.before span

abbrev items := ResourceStatementSource.items cell?
abbrev Corresponds := ResourceStatementSource.Corresponds replay
abbrev check := ResourceStatementSource.check replay

theorem check_sound {layout sites cells} (h : check layout sites cells = .ok ()) :
    Finite.sameCounts sites.keys (cells.map (·.span.start)) = true ∧
    ∀ i ∈ cells, Corresponds layout sites i := ResourceStatementSource.check_sound h

end VastitasKernel.ResourceCellSource
