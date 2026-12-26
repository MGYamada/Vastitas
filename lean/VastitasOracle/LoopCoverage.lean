import VastitasKernel.MidIR.Lower
import VastitasKernel.IndexedSemantics

set_option autoImplicit false

/-! A control-flow region has no instruction of its own. Each theorem pairs the
blocks and jumps that one constructor becomes with its meaning in Core. The
agreement of whole loops with their MidIR for every number of iterations is
tested, not proved. -/
namespace VastitasOracle.MidIR
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics

/-- The jumps that leave a region define the values of its body. -/
theorem region_constructor_coverage (m : Core.Module) (label : Nat) (parameters : List Core.Parameter)
    (flow : Core.Flow) (body : Core.Term) (values : Values) (fuel : Nat) :
    OpensRegion label parameters flow body ∧
    eval m (fuel+1) values (.region label parameters flow body) =
      (do let exit ← execFlow (eval m fuel) fuel values flow
          guard (exit.label = label)
          eval m fuel (← bindParameters values parameters exit.values) body) :=
  ⟨opens_region label parameters flow body, rfl⟩

theorem jump_constructor_coverage (term : Values → Core.Term → Option Value) (label : Nat)
    (arguments : List Core.Term) (values : Values) (fuel : Nat) :
    LeavesJump label arguments ∧
    execFlow term (fuel+1) values (.jump label arguments) =
      (do return ⟨label, ← arguments.mapM (term values)⟩) :=
  ⟨leaves_jump label arguments, rfl⟩

theorem flow_branch_constructor_coverage (term : Values → Core.Term → Option Value) (condition : Core.Term)
    (yes no : Core.Flow) (values : Values) (fuel : Nat) :
    SplitsFlow condition yes no ∧
    execFlow term (fuel+1) values (.branch condition yes no) =
      (do let .boolean choice ← term values condition | none
          execFlow term fuel values (if choice then yes else no)) :=
  ⟨splits_flow condition yes no, rfl⟩

theorem flow_let_constructor_coverage (term : Values → Core.Term → Option Value) (symbol : Nat)
    (value : Core.Term) (body : Core.Flow) (values : Values) (fuel : Nat) :
    BindsFlow symbol value body ∧
    execFlow term (fuel+1) values (.letE symbol value body) =
      (do execFlow term fuel (bindValue values symbol (← term values value)) body) :=
  ⟨binds_flow symbol value body, rfl⟩

theorem join_constructor_coverage (term : Values → Core.Term → Option Value) (label : Nat)
    (parameters : List Core.Parameter) (body rest : Core.Flow) (values : Values) (fuel : Nat) :
    MeetsJoin label parameters body rest ∧
    execFlow term (fuel+1) values (.join label parameters body rest) =
      (do let exit ← execFlow term fuel values rest
          if exit.label = label then execFlow term fuel (← bindParameters values parameters exit.values) body
          else some exit) :=
  ⟨meets_join label parameters body rest, rfl⟩

/-- The rank has no part in the result or in the lowered blocks. -/
theorem loop_constructor_coverage (term : Values → Core.Term → Option Value) (label : Nat)
    (parameters : List Core.Parameter) (initial : List Core.Term) (rank : List Core.Measure)
    (body : Core.Flow) (values : Values) (fuel : Nat) :
    RepeatsLoop label parameters initial rank body ∧
    execFlow term (fuel+1) values (.loop label parameters initial rank body) =
      (do iterate (fun values => execFlow term fuel values body) label parameters values fuel
            (← initial.mapM (term values))) :=
  ⟨repeats_loop label parameters initial rank body, rfl⟩

end VastitasOracle.MidIR
