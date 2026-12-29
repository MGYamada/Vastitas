import VastitasOracle.CompositionStraight

set_option autoImplicit false

/-! Functions that read one finite table, and functions that forward a call.

A foreign caller can pass any `i32` word for a finite argument. The values of
the straight functions cover the words that are ordinals of declared tags
(`Composition.straight_computes`). The theorems here cover every word. A
function whose Core body reads one table at its own parameters, in any order,
returns the ordinal of the selected tag inside the domain and `0xFFFFFFFF`
outside it. A function whose Core body passes its parameters to another
function returns what the callee returns for the same words. -/
namespace VastitasOracle.TableFunction
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.FiniteLookup (Plan decodeKey)
open VastitasKernel.MidIR.StraightLine (levelOf)
open VastitasOracle.Composition (Straight level_spec linked_level linked_function resolver_some)
open VastitasOracle.StageValidation (expect_some matchedWith_spec)

/-! ## Bodies -/

/-- Copy symbols to temporaries, in order, before a body. Each operand holds
the temporary, the symbol and its annotation. -/
def freeze : List (Nat × Nat × Core.Result) → Core.Term → Core.Term
  | [], body => body
  | (temp, symbol, ann) :: rest, body => .letE temp (.variable symbol ann) (freeze rest body)

/-- The temporaries differ from each other and from the copied symbols. -/
def Fresh (operands : List (Nat × Nat × Core.Result)) : Prop :=
  (operands.map (·.1)).Nodup ∧ ∀ o ∈ operands, ∀ p ∈ operands, o.1 ≠ p.2.1

/-- A body that reads one table at the frozen operands. -/
def lookupBody (site : FiniteLookup) (operands : List (Nat × Nat × Core.Result)) : Core.Term :=
  .scope (freeze operands (.finiteLookup site (operands.map (·.1))))

/-- A body that calls one function with the frozen operands. -/
def forwardBody (callee : Nat) (result : Core.Result) (operands : List (Nat × Nat × Core.Result)) : Core.Term :=
  .scope (freeze operands (.call callee (operands.map fun o => .variable o.1 o.2.2) [] result))

/-- The position of a parameter by its symbol. -/
def position (params : List Core.Parameter) (symbol : Nat) : Option Nat :=
  (params.zipIdx.map fun (p, i) => (p.symbol, i)).lookup symbol

private theorem simple_freeze : ∀ (operands : List (Nat × Nat × Core.Result)) (body : Core.Term),
    StraightLine.simple (freeze operands body) = StraightLine.simple body
  | [], _ => rfl
  | (_, _, _) :: rest, body => by simp [freeze, StraightLine.simple, simple_freeze rest body]

private theorem returned_freeze : ∀ (operands : List (Nat × Nat × Core.Result)) (body : Core.Term),
    StraightLine.returned (freeze operands body) = StraightLine.returned body
  | [], _ => rfl
  | (_, _, _) :: rest, body => returned_freeze rest body

private theorem calls_freeze : ∀ (operands : List (Nat × Nat × Core.Result)) (body : Core.Term),
    (freeze operands body).callIds = body.callIds
  | [], _ => rfl
  | (_, _, _) :: rest, body => by simp [freeze, Core.Term.callIds, calls_freeze rest body]

/-- A frozen body does not fold to a literal when its end does not. -/
private theorem integer_freeze (operands : List (Nat × Nat × Core.Result)) {body : Core.Term}
    (h : ∀ ctx v, ¬ ExactFold.Folded ctx body v) : ExactFold.integer (.scope (freeze operands body)) = none := by
  have open_ : ∀ (operands : List (Nat × Nat × Core.Result)) ctx v, ¬ ExactFold.Folded ctx (freeze operands body) v := by
    intro operands
    induction operands with
    | nil => exact h
    | cons o rest ih => intro ctx v folded; cases folded with | bind _ tail => exact ih _ _ tail
  cases found : ExactFold.integer (.scope (freeze operands body)) with
  | none => rfl
  | some n => cases n.2 with | scope inner => exact (open_ operands _ _ inner).elim

private theorem mapM_same {α β : Type} {f g : α → Option β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) →
    xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.mapM_cons, h x List.mem_cons_self, mapM_same fun y mem => h y (List.mem_cons_of_mem _ mem)]

/-- A walk of frozen operands consumes no instruction. It binds each temporary
to the slot of its symbol. -/
private theorem walk_freeze {resolve : Nat → Option CallTarget} {body : Core.Term} {r : Nat}
    {s' : StraightLine.State} : ∀ {operands : List (Nat × Nat × Core.Result)} {ctx : List (Nat × Nat)}
      {s : StraightLine.State}, Fresh operands →
      StraightLine.walk resolve ctx (freeze operands body) s = some (r, s') →
      ∃ slots ctx' lets, operands.mapM (fun o => ctx.lookup o.2.1) = some slots ∧
        operands.mapM (fun o => ctx'.lookup o.1) = some slots ∧
        (∀ x, x ∉ operands.map (·.1) → ctx'.lookup x = ctx.lookup x) ∧
        StraightLine.walk resolve ctx' body ⟨s.ops, s.next, lets⟩ = some (r, s')
  | [], ctx, s, _, h => ⟨[], ctx, s.lets, rfl, rfl, fun _ _ => rfl, h⟩
  | (temp, symbol, ann) :: rest, ctx, s, fresh, h => by
    simp only [freeze, StraightLine.walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨k, found, rfl⟩, h⟩ := h
    obtain ⟨nodup, apart⟩ := fresh
    simp only [List.map_cons, List.nodup_cons] at nodup
    have fresh' : Fresh rest := ⟨nodup.2, fun o ho p hp => apart o (List.mem_cons_of_mem _ ho) p (List.mem_cons_of_mem _ hp)⟩
    obtain ⟨slots, ctx', lets, places, temps, others, walked⟩ := walk_freeze fresh' h
    have same : rest.mapM (fun o => List.lookup o.2.1 ((temp, k) :: ctx)) = rest.mapM (fun o => ctx.lookup o.2.1) := by
      refine mapM_same fun o mem => ?_
      have ne : (o.2.1 == temp) = false := by
        simpa using Ne.symm (apart (temp, symbol, ann) List.mem_cons_self o (List.mem_cons_of_mem _ mem))
      simp [List.lookup, ne]
    refine ⟨k :: slots, ctx', lets, ?_, ?_, fun x out => ?_, walked⟩
    · rw [same] at places
      simp [List.mapM_cons, found, places]
    · simp [List.mapM_cons, others temp nodup.1, temps]
    · simp only [List.map_cons, List.mem_cons, not_or] at out
      have ne : (x == temp) = false := by simpa using out.1
      rw [others x out.2]
      simp [List.lookup, ne]

private theorem walk_variables {resolve : Nat → Option CallTarget} {ctx : List (Nat × Nat)} :
    ∀ {operands : List (Nat × Nat × Core.Result)} {slots refs : List Nat} {s s' : StraightLine.State},
      operands.mapM (fun o => ctx.lookup o.1) = some slots →
      StraightLine.walkArgs resolve ctx (operands.map fun o => .variable o.1 o.2.2) s = some (refs, s') →
      refs = slots ∧ s' = s
  | [], slots, refs, s, s', found, h => by
    cases found; cases h; exact ⟨rfl, rfl⟩
  | (temp, _, _) :: rest, slots, refs, s, s', found, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨k, here, more, others, rfl⟩ := found
    simp only [List.map_cons, StraightLine.walkArgs, StraightLine.walk, here, Option.map_some, Option.bind_eq_bind,
      Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨_, _⟩, args, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := walk_variables others args
    exact ⟨rfl, rfl⟩

/-! ## Blocks -/

/-- A function of one block that applies one operation to its parameters and
returns the result. -/
def Applies {p : Phase} (f : MidIR.Function p) (code : Opcode p) (slots : List Nat) : Prop :=
  ∃ token, f.blocks = #[⟨f.params, #[⟨code, slots.map (⟨0, ·⟩)⟩], .ret token ⟨0, f.params.size⟩⟩]

section Module
variable {json : Lean.Json} {main : Bool} {req : PackageLink.Request json main} {header : LLVM.TargetHeader}

/-- The execution phase has a function at each index of the originals. -/
private theorem linked_slot (linked : PackageLink.Linked req) {i id : Nat} (atId : linked.originals[i]? = some id) :
    ∃ f, linked.exe.functions[i]? = some f := by
  have size := linked.lowering
  simp only [PackageLink.aligned, Bool.and_eq_true, beq_iff_eq] at size
  have bound : i < linked.opt.functions.size := size.1 ▸ (Array.getElem?_eq_some_iff.mp atId).1
  have executed := linked.executed
  simp only [MidIR.Module.execute, bind, Option.bind_eq_some_iff] at executed
  obtain ⟨_, _, fs, mapped, out⟩ := executed
  obtain ⟨len, -⟩ := Support.mapM_some_index (Support.array_list_mapM mapped)
  refine ⟨linked.exe.functions[i]'?_, Array.getElem?_eq_getElem _⟩
  rw [← Option.some.inj out]
  simpa [← Array.length_toList, len] using bound

/-- The optimization function of a frozen lookup or call applies one operation. -/
private theorem applied (a : LLVM.ExactFlow.Artifact req header) {i id : Nat} {fn : Core.Function}
    {g : MidIR.Function .optimization} (atId : a.linked.originals[i]? = some id)
    (atOpt : a.linked.opt.functions[i]? = some g) (found : (PackageLink.functions req)[id]? = some fn)
    (straight : Straight (PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id)
    {operands : List (Nat × Nat × Core.Result)} (fresh : Fresh operands) {last : Core.Term}
    (body : fn.body = .scope (freeze operands last)) (literal : ExactFold.integer fn.body = none)
    (noView : StraightLine.returned last = none)
    {code : Opcode .optimization}
    (final : ∀ (ctx : List (Nat × Nat)) (slots : List Nat) (s s' : StraightLine.State) (r : Nat),
      operands.mapM (fun o => ctx.lookup o.1) = some slots →
      StraightLine.walk (Composition.programResolver a.linked.originals a.linked.opt) ctx last s = some (r, s') →
        StraightLine.expect code slots s = some (r, s')) :
    ∃ slots, operands.mapM (fun o => position fn.parameters o.2.1) = some slots ∧ Applies g code slots ∧
      g.params.size = fn.parameters.length := by
  obtain ⟨fn', w, found', valid, -⟩ := level_spec a.straight.checked atOpt atId (linked_level a.linked a.straight atId straight)
  cases Option.some.inj (found.symm.trans found')
  simp only [StraightLine.validateWith, StraightLine.folded, literal, Bool.and_false, Bool.false_and, Bool.or_false,
    decide_eq_true_eq] at valid
  obtain ⟨b, token, r, s, blocks, term, params, size, walked, empty, -⟩ := matchedWith_spec valid
  simp only [body, StraightLine.walkResult, StraightLine.returned, returned_freeze, noView] at walked
  obtain ⟨slots, ctx, lets, places, temps, -, walked⟩ := walk_freeze fresh (by simpa only [StraightLine.walk] using walked)
  obtain ⟨ops, rfl, -⟩ := expect_some (final ctx slots _ _ _ temps walked)
  refine ⟨slots, places, ⟨token, ?_⟩, by rw [← params, size]⟩
  obtain ⟨ps, ops', term'⟩ := b
  dsimp only at ops term params empty
  subst params term
  rw [empty] at ops
  rw [blocks, ← Array.toList_inj.mp (show ops'.toList = #[_].toList from ops)]

/-- The phase translation keeps the block. -/
private theorem executed {env : Environment} {g : MidIR.Function .optimization} {f : MidIR.Function .execution}
    (h : g.execute env = some f) {code : Opcode .optimization} {code' : Opcode .execution} {slots : List Nat}
    (made : code.execute env = some code') (block : Applies g code slots) : Applies f code' slots := by
  obtain ⟨token, blocks⟩ := block
  simp only [MidIR.Function.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, mapped, _, _, out⟩ := h
  cases Option.some.inj out
  refine ⟨token, ?_⟩
  simp [blocks, MidIR.Block.execute, MidIR.Op.execute, made] at mapped
  exact mapped.symm

/-- Parameters of a first block without captured values keep their slots. -/
private theorem slots_kept {n : Nat} : ∀ {slots : List Nat}, (∀ k ∈ slots, k < n) →
    (slots.map (⟨0, ·⟩ : Nat → Ref)).mapM (LLVM.ExactFlow.slotOf 0 n 0
      (Std.HashMap.ofList (([] : List Ref).zipIdx n))) = some slots
  | [], _ => rfl
  | k :: slots, inside => by
    have rest := slots_kept fun j mem => inside j (List.mem_cons_of_mem k mem)
    have here : LLVM.ExactFlow.slotOf 0 n 0 (Std.HashMap.ofList (([] : List Ref).zipIdx n)) ⟨0, k⟩ = some k := by
      simp [LLVM.ExactFlow.slotOf]
    simp only [List.map_cons, List.mapM_cons, here, rest, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The model of such a function applies the translated operation to the same
arguments. -/
private theorem modeled (a : LLVM.ExactFlow.Artifact req header) {i : Nat} {f : MidIR.Function .execution}
    (atSlot : a.linked.exe.functions[i]? = some f) {code : Opcode .execution} {slots : List Nat}
    (block : Applies f code slots) (inside : ∀ k ∈ slots, k < f.params.size) :
    ∃ op, LLVM.ExactFlow.translateOp code slots
        ((LLVM.ExactFlow.Table.of a.exe).for a.exe a.linked.outputs f) = some op ∧
      ∀ (words : List Indexed.Core.Semantics.Value), words.length = f.params.size → ∀ d,
        FlowRefinement.invoke a.model (d + 1) i words =
          LLVM.ExactFlow.evalOp (FlowRefinement.invoke a.model d) words.toArray op a.model.primitives a.model.tables := by
  obtain ⟨-, -, -, functions⟩ := FlowRefinement.translate_module a.lowered
  obtain ⟨fn, found, lowered⟩ := Support.mapM_some_getElem? (Support.array_list_mapM functions)
    (index := i) (by simpa using (ExactFlow.assembled_functions a.assembled).2 i f atSlot)
  simp only [Array.getElem?_toList] at found
  obtain ⟨-, extra, first, size, blocks⟩ := FlowRefinement.translate_function lowered
  obtain ⟨token, shape⟩ := block
  obtain ⟨blk, at_, translated⟩ := blocks 0
    ⟨f.params, #[⟨code, slots.map (⟨0, ·⟩)⟩], .ret token ⟨0, f.params.size⟩⟩ (by rw [shape]; rfl)
  obtain ⟨live, captured, arity, -, ops, exit⟩ := FlowRefinement.translate_block translated
  cases Option.some.inj (first.symm.trans captured)
  have slot (k : Nat) (low : k ≤ f.params.size) : LLVM.ExactFlow.slotOf 0 f.params.size 0
      (Std.HashMap.ofList (([] : List Ref).zipIdx f.params.size)) ⟨0, k⟩ = some k := by
    simp [LLVM.ExactFlow.slotOf]
  have args := slots_kept inside
  simp only [List.length_nil] at ops exit arity
  simp only [List.mapM_cons, List.mapM_nil, args, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at ops
  obtain ⟨params, body, last⟩ := blk
  dsimp only at ops exit arity
  obtain ⟨op, made, joined⟩ := ops
  subst joined
  cases exit with
  | ret returned =>
    rename_i k
    rw [slot _ (Nat.le_refl _)] at returned
    cases returned
    have whole : fn.blocks = #[⟨params, [op], .ret f.params.size⟩] := by
      apply Array.ext_getElem?
      intro n
      cases n with
      | zero => simpa using at_
      | succ n => simp [size, shape]
    have steps : fn.steps = 1 := by simp [LLVM.ExactFlow.Func.steps, LLVM.ExactFlow.Func.looping, whole, LLVM.ExactFlow.Block.back?]
    refine ⟨op, made, fun words len d => ?_⟩
    simp only [FlowRefinement.invoke, found, Option.bind_eq_bind, Option.bind_some, steps, FlowRefinement.runBlocks, whole]
    have fits : words.length = params.length := by rw [arity, len]; simp
    simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.bind_some, fits, guard, ↓reduceIte, Option.pure_def, FlowRefinement.runOps]
    cases LLVM.ExactFlow.evalOp (FlowRefinement.invoke a.model d) words.toArray op a.model.primitives a.model.tables with
    | none => rfl
    | some v => simp [← len]

/-- The operands are parameters. -/
private theorem position_inside {params : List Core.Parameter} {symbol k : Nat} (h : position params symbol = some k) :
    k < params.length := by
  obtain ⟨-, at_⟩ : 0 ≤ k ∧ ∃ p, params[k]? = some p := by
    unfold position at h
    revert h
    suffices ∀ (ps : List Core.Parameter) (n : Nat),
        ((ps.zipIdx n).map fun (p, i) => (p.symbol, i)).lookup symbol = some k → n ≤ k ∧ ∃ p, ps[k - n]? = some p by
      intro h; simpa using this params 0 h
    intro ps
    induction ps with
    | nil => intro n h; simp at h
    | cons p ps ih =>
      intro n h
      simp only [List.zipIdx_cons, List.map_cons, List.lookup] at h
      split at h
      · cases h; exact ⟨Nat.le_refl _, p, by simp⟩
      · obtain ⟨low, q, at_⟩ := ih (n + 1) h
        exact ⟨by omega, q, by rw [show k - n = (k - (n + 1)) + 1 by omega]; simpa using at_⟩
  obtain ⟨p, at_⟩ := at_
  exact (List.getElem?_eq_some_iff.mp at_).1

private theorem positions_inside {params : List Core.Parameter} : ∀ {operands : List (Nat × Nat × Core.Result)}
    {slots : List Nat}, operands.mapM (fun o => position params o.2.1) = some slots → ∀ k ∈ slots, k < params.length
  | [], _, h => by cases h; simp
  | o :: rest, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨k, here, more, others, rfl⟩ := h
    intro j mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact position_inside here
    · exact positions_inside others j mem

private theorem reads {α : Type} {words : List α} : ∀ {slots : List Nat}, (∀ k ∈ slots, k < words.length) →
    ∃ out, slots.mapM (words[·]?) = some out
  | [], _ => ⟨[], rfl⟩
  | k :: slots, inside => by
    obtain ⟨out, rest⟩ := reads fun j mem => inside j (List.mem_cons_of_mem k mem)
    exact ⟨words[k]'(inside k List.mem_cons_self) :: out,
      by simp [List.mapM_cons, List.getElem?_eq_getElem (inside k List.mem_cons_self), rest]⟩

private theorem reads_natural {words : List Nat} : ∀ {slots digits : List Nat},
    slots.mapM (words[·]?) = some digits →
      slots.mapM ((words.map Indexed.Core.Semantics.Value.natural).toArray[·]?) = some (digits.map .natural)
  | [], _, h => by cases h; rfl
  | k :: slots, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨n, here, rest, others, rfl⟩ := h
    have tail := reads_natural others
    have head : (words.map Indexed.Core.Semantics.Value.natural).toArray[k]? = some (.natural n) := by simp [here]
    simp only [List.mapM_cons, head, tail, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons]

/-! ## Every foreign word -/

/-- What a function returns that reads one table at its parameters. For all
words that a foreign caller passes, the model returns the ordinal of the tag
that the checked table selects for the named operands. It returns `0xFFFFFFFF`
when a word is outside its domain. -/
def Selects (a : LLVM.ExactFlow.Artifact req header) (i : Nat) (fn : Core.Function) (site : FiniteLookup)
    (operands : List (Nat × Nat × Core.Result)) : Prop :=
  ∃ (plan : Plan a.exe.env site) (slots : List Nat), site.plan? a.exe.env = some plan ∧
    operands.mapM (fun o => position fn.parameters o.2.1) = some slots ∧
    ∀ words : List Nat, words.length = fn.parameters.length → ∃ digits, slots.mapM (words[·]?) = some digits ∧
      ∀ d, FlowRefinement.invoke a.model (d + 1) i (words.map .natural) =
        some (.natural (((decodeKey plan.domains digits).bind fun key =>
          (plan.atKey key).bind (plan.range.idxOf? ·)).getD LLVM.TableLoad.missing))

/-- What a function returns that passes its parameters to another function:
the result of the callee for the same words, one call deeper. -/
def Forwards (a : LLVM.ExactFlow.Artifact req header) (i callee : Nat) (fn : Core.Function)
    (operands : List (Nat × Nat × Core.Result)) : Prop :=
  ∃ (j : Nat) (slots : List Nat), a.linked.originals[j]? = some callee ∧
    operands.mapM (fun o => position fn.parameters o.2.1) = some slots ∧
    ∀ words : List Indexed.Core.Semantics.Value, words.length = fn.parameters.length →
      ∃ args, slots.mapM (words[·]?) = some args ∧
        ∀ d, FlowRefinement.invoke a.model (d + 1) i words = FlowRefinement.invoke a.model d j args

/-- A function that reads one table at its parameters, in any order and
number, keeps the contract for every word. -/
theorem lookup_words (a : LLVM.ExactFlow.Artifact req header) {i id : Nat} {fn : Core.Function}
    (atId : a.linked.originals[i]? = some id) (found : (PackageLink.functions req)[id]? = some fn)
    (plain : LLVM.ExactFlow.observedEntry req ≠ some id) {site : FiniteLookup}
    {operands : List (Nat × Nat × Core.Result)} (fresh : Fresh operands) (body : fn.body = lookupBody site operands) :
    Selects a i fn site operands := by
  have straight : Straight (PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id :=
    .intro found plain (by simp [body, lookupBody, StraightLine.simple, simple_freeze])
      (by simp [body, lookupBody, Core.Term.callIds, calls_freeze])
  have literal : ExactFold.integer fn.body = none := by rw [body]; exact integer_freeze operands fun _ _ h => nomatch h
  obtain ⟨f, atSlot⟩ : ∃ f, a.linked.exe.functions[i]? = some f := linked_slot a.linked atId
  obtain ⟨g, atOpt, step, -, params, -⟩ := linked_function a.linked atSlot
  obtain ⟨slots, places, block, arity⟩ := applied a atId atOpt found straight fresh body literal rfl
    (code := .lookupTag site) fun ctx slots s s' r temps walked => by
      simp only [StraightLine.walk, List.mapM_map, Function.comp_def, temps, Option.bind_eq_bind, Option.bind_some] at walked
      exact walked
  have size : f.params.size = fn.parameters.length := params ▸ arity
  obtain ⟨op, made, runs⟩ := modeled a atSlot (executed step rfl block)
    fun k mem => size ▸ positions_inside places k mem
  simp only [LLVM.ExactFlow.translateOp, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at made
  obtain ⟨index, at_, rfl⟩ := made
  obtain ⟨-, data, -, -⟩ := FlowRefinement.translate_module a.lowered
  obtain ⟨rows, table, held⟩ := (data f).lookups at_
  simp only [LLVM.ExactFlow.finiteTable?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at table
  obtain ⟨plan, planned, dense, built, rfl⟩ := table
  refine ⟨plan, slots, planned, places, fun words len => ?_⟩
  obtain ⟨digits, read⟩ := reads (words := words) fun k mem => len ▸ positions_inside places k mem
  refine ⟨digits, read, fun d => ?_⟩
  rw [runs (words.map .natural) (by simp [len, size]) d]
  have values := reads_natural read
  simp only [LLVM.ExactFlow.evalOp, held, values, LLVM.ExactFlow.FiniteTable.lookup, FlowRefinement.digits_back,
    FiniteLookup.dense_refines plan built digits, liftM, monadLift, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]

/-- A function that passes its parameters to another function, in any order
and number, returns what the callee returns for the same words. -/
theorem forward_words (a : LLVM.ExactFlow.Artifact req header) {i id callee : Nat} {fn : Core.Function}
    {result : Core.Result} (atId : a.linked.originals[i]? = some id)
    (found : (PackageLink.functions req)[id]? = some fn)
    (straight : Straight (PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id)
    {operands : List (Nat × Nat × Core.Result)} (fresh : Fresh operands)
    (body : fn.body = forwardBody callee result operands) : Forwards a i callee fn operands := by
  have literal : ExactFold.integer fn.body = none := by rw [body]; exact integer_freeze operands fun _ _ h => nomatch h
  obtain ⟨f, atSlot⟩ : ∃ f, a.linked.exe.functions[i]? = some f := linked_slot a.linked atId
  obtain ⟨g, atOpt, step, -, params, -⟩ := linked_function a.linked atSlot
  obtain ⟨t, resolved⟩ : ∃ t, Composition.programResolver a.linked.originals a.linked.opt callee = some t := by
    obtain ⟨fn', w, found', valid, -⟩ := level_spec a.straight.checked atOpt atId (linked_level a.linked a.straight atId straight)
    cases Option.some.inj (found.symm.trans found')
    simp only [StraightLine.validateWith, StraightLine.folded, literal, Bool.and_false, Bool.false_and, Bool.or_false,
      decide_eq_true_eq] at valid
    obtain ⟨_, _, _, _, _, _, _, _, walked, -⟩ := matchedWith_spec valid
    simp only [body, forwardBody, StraightLine.walkResult, StraightLine.returned, returned_freeze] at walked
    obtain ⟨_, _, _, _, _, _, walked⟩ := walk_freeze fresh (by simpa only [forwardBody, StraightLine.walk] using walked)
    simp only [StraightLine.walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at walked
    obtain ⟨t, resolved, -⟩ := walked
    exact ⟨t, resolved⟩
  obtain ⟨j, h, atCallee, atTarget, rfl⟩ := resolver_some resolved
  obtain ⟨slots, places, block, arity⟩ := applied a atId atOpt found straight fresh body literal rfl
    (code := .call h.target) fun ctx slots s s' r temps walked => by
      simp only [StraightLine.walk, resolved, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at walked
      obtain ⟨⟨refs, s₁⟩, args, walked⟩ := walked
      obtain ⟨rfl, rfl⟩ := walk_variables temps args
      exact walked
  have size : f.params.size = fn.parameters.length := params ▸ arity
  obtain ⟨op, made, runs⟩ := modeled a atSlot (executed step rfl block)
    fun k mem => size ▸ positions_inside places k mem
  cases Option.some.inj made
  have symbol : h.target.symbol = j := (PackageLink.aligned_symbol a.linked.lowering atTarget).1
  refine ⟨j, slots, atCallee, places, fun words len => ?_⟩
  obtain ⟨args, read⟩ := reads (words := words) fun k mem => len ▸ positions_inside places k mem
  refine ⟨args, read, fun d => ?_⟩
  rw [runs words (by rw [len, size]) d]
  have values : slots.mapM (words.toArray[·]?) = some args := by simpa using read
  simp only [LLVM.ExactFlow.evalOp, liftM, monadLift, values, symbol, Option.bind_eq_bind, Option.bind_some]

end Module

end VastitasOracle.TableFunction
