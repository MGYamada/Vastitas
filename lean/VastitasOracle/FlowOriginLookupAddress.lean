import VastitasOracle.FlowOriginLookupRows
set_option autoImplicit false

namespace VastitasOracle.FlowWires.Lookup
open VastitasKernel LLVM ExactFlow Framing ExactLibrary FlowMachine MidIR FlowData TableLoad

/-- Only the axis tests contribute arguments. The arithmetic and the final
selection of the fallback row leave the accumulated list unchanged. -/
structure Printed (i dst : Nat) (args : List Nat) (emit : Instr → Line) : Prop where
  test : ∀ axis width, (emit (.below (.ok axis) (.arg axis) (.word width))).text =
    compare i dst axis (args[axis]?.getD 0) width
  both : ∀ axis a b, (emit (.both (.inside axis) a b)).text.startsWith "  %in"
  mul : ∀ axis a b, (emit (.mul (.base axis) a b)).text.startsWith "  %base"
  add : ∀ axis a b, (emit (.add (.index axis) a b)).text.startsWith "  %in"
  select : ∀ a b t, (emit (.select .row a b t)).text.startsWith "  %row"

variable (c : Constants) (fn i dst : Nat) (params : List Kind) (w : PhiInputs) (ops : Array Op)
    (args : List Nat) (safe : ∀ x ∈ args, x < 100000) (emit : Instr → Line)
    (h : Printed i dst args emit)

include h safe in
theorem extend (ds : List Nat) (axis : Nat) (a : Address) (len : axis + ds.length = args.length)
    (init : Steps (FlowMachine.row c fn i params) ((a.instrs.map emit).map Line.text) (running w ops)
      (writing w ops none (args.take axis).toArray none)) :
    Steps (FlowMachine.row c fn i params) ((((a.extend ds axis).instrs.map emit).map Line.text))
      (running w ops) (writing w ops none args.toArray none) := by
  induction ds generalizing axis a with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    rw [Address.extend]
    simpa [len] using init
  | cons d ds ih =>
    have lt : axis < args.length := by simp only [List.length_cons] at len; omega
    rw [Address.extend]
    apply ih _ _ (by simp only [List.length_cons] at len; omega)
    simp only [Address.push,List.map_append,List.map_cons,List.map_nil,h.test,
      List.getElem?_eq_getElem lt,Option.getD_some]
    apply steps_append init
    have bound := safe args[axis] (List.getElem_mem ..)
    have take : (args.take (axis+1)).toArray = (args.take axis).toArray.push args[axis] := by
      rw [List.take_succ_eq_append_getElem lt]
      simp
    rw [take]
    exact .cons (read_compare _ _ _ _ _ _ _ _ _ _ _ bound)
      (.cons (idle _ _ _ _ _ _ _ _ (.inl (h.both ..)))
      (.cons (idle _ _ _ _ _ _ _ _ (.inr (.inl (h.mul ..))))
      (.cons (idle _ _ _ _ _ _ _ _ (.inl (h.add ..))) .nil)))

include h safe in
theorem address_rows (ds : List Nat) (len : ds.length = args.length) :
    Steps (FlowMachine.row c fn i params) (((TableLoad.address ds).1.map emit).map Line.text)
      (running w ops) (writing w ops none args.toArray none) := by
  cases ds with
  | nil =>
    have e : args = [] := List.length_eq_zero_iff.mp len.symm
    subst args
    exact .nil
  | cons d ds =>
    have lt : 0 < args.length := by simp [←len]
    simp only [TableLoad.address,List.map_append,List.map_cons,List.map_nil]
    refine steps_append (extend c fn i dst params w ops args safe emit h ds 1 _
      (by simp [←len,Nat.add_comm]) ?_) (.cons (idle _ _ _ _ _ _ _ _ (.inr (.inr (h.select ..)))) .nil)
    simp only [List.map_cons,List.map_nil,h.test,List.getElem?_eq_getElem lt,Option.getD_some]
    rw [List.take_succ_eq_append_getElem lt]
    exact .cons (read_compare _ _ _ _ _ _ _ #[] _ _ _ (safe _ (List.getElem_mem ..))) .nil

end VastitasOracle.FlowWires.Lookup
