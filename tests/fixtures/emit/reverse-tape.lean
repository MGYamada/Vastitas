import VastitasKernel.IndexedRuntime
import VastitasKernel.AlgebraRuntime
import VastitasKernel.SmoothRuntime

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace VastitasGenerated

def map_0 : VastitasKernel.AlgebraRuntime.Map :=
  (VastitasKernel.AlgebraRuntime.Map.mk 1 ([] : List VastitasKernel.AlgebraRuntime.Poly) ([([(VastitasKernel.AlgebraRuntime.Term.mk [1] (mkRat (1 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly), ([(VastitasKernel.AlgebraRuntime.Term.mk [2] (mkRat (1 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly))

def map_1 : VastitasKernel.AlgebraRuntime.Map :=
  (VastitasKernel.AlgebraRuntime.Map.mk 2 ([] : List VastitasKernel.AlgebraRuntime.Poly) ([([(VastitasKernel.AlgebraRuntime.Term.mk [2, 0] (mkRat (1 : Int) 1)), (VastitasKernel.AlgebraRuntime.Term.mk [0, 1] (mkRat (1 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly))

def map_2 : VastitasKernel.AlgebraRuntime.Map :=
  (VastitasKernel.AlgebraRuntime.Map.mk 1 ([] : List VastitasKernel.AlgebraRuntime.Poly) ([([(VastitasKernel.AlgebraRuntime.Term.mk [1] (mkRat (6 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly))

def jacobian_0 : List (List VastitasKernel.AlgebraRuntime.Poly) :=
  ([([([(VastitasKernel.AlgebraRuntime.Term.mk [0] (mkRat (1 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly), ([(VastitasKernel.AlgebraRuntime.Term.mk [1] (mkRat (2 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly)] : List (List VastitasKernel.AlgebraRuntime.Poly))

def jacobian_1 : List (List VastitasKernel.AlgebraRuntime.Poly) :=
  ([([([(VastitasKernel.AlgebraRuntime.Term.mk [1, 0] (mkRat (2 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly), ([([(VastitasKernel.AlgebraRuntime.Term.mk [0, 0] (mkRat (1 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly)] : List (List VastitasKernel.AlgebraRuntime.Poly))

def f_8 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : VastitasKernel.SmoothRuntime.Program) (v_3 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_4 := (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_1 v_1 v_2 v_3); (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_0 v_0 v_1 v_4))

def f_9 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : VastitasKernel.SmoothRuntime.Program) (v_3 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_4 := (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_1 v_1 v_2 v_3); (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_0 v_0 v_1 v_4))

def f_10 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : VastitasKernel.SmoothRuntime.Program) (v_3 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_4 := (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_1 v_1 v_2 v_3); (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_0 v_0 v_1 v_4))

def f_11 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : VastitasKernel.SmoothRuntime.Program) (v_3 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_4 := (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_1 v_1 v_2 v_3); (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_0 v_0 v_1 v_4))

def f_0 (v_1 : VastitasKernel.SmoothRuntime.Tape) (v_2 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (VastitasKernel.SmoothRuntime.backward v_1 v_2)

def f_1 (v_3 : VastitasKernel.SmoothRuntime.Program) (v_4 : VastitasKernel.SmoothRuntime.Program) : VastitasKernel.SmoothRuntime.Tape :=
  (VastitasKernel.SmoothRuntime.linearize v_3 v_4)

def f_2 (v_5 : Bool) (v_6 : VastitasKernel.SmoothRuntime.Program) (v_7 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_17 := (if v_5 then (VastitasKernel.SmoothRuntime.linearize (VastitasKernel.SmoothRuntime.Program.compose (VastitasKernel.SmoothRuntime.Program.primitive map_1) (VastitasKernel.SmoothRuntime.Program.primitive map_0)) v_6) else (VastitasKernel.SmoothRuntime.linearize (VastitasKernel.SmoothRuntime.Program.primitive map_2) v_6)); (VastitasKernel.SmoothRuntime.backward v_17 v_7))

def f_3 (v_8 : Bool) : VastitasKernel.SmoothRuntime.Program :=
  (if v_8 then (VastitasKernel.SmoothRuntime.Program.compose (VastitasKernel.SmoothRuntime.Program.primitive map_1) (VastitasKernel.SmoothRuntime.Program.primitive map_0)) else (VastitasKernel.SmoothRuntime.Program.primitive map_2))

def f_4 (v_9 : Bool) (v_10 : VastitasKernel.SmoothRuntime.Program) (v_11 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_19 := (VastitasKernel.SmoothRuntime.linearize (let v_18 := v_9; (f_3 v_18)) v_10); (VastitasKernel.SmoothRuntime.backward v_19 v_11))

def f_5 (v_12 : Bool) (v_13 : Int) : Int :=
  (if v_12 then (0 : Int) else v_13)

def f_6 (v_14 : (Option VastitasKernel.SmoothRuntime.Fiber)) (v_15 : VastitasKernel.SmoothRuntime.Program) (v_16 : Int) : Bool :=
  (((VastitasKernel.SmoothRuntime.fiberAt v_14 v_15) && ((Prod.fst (VastitasKernel.SmoothRuntime.component v_14 0)) == v_16)) && ((Prod.snd (VastitasKernel.SmoothRuntime.component v_14 0)) == (1 : Int)))

def f_7 : Int :=
  (let v_20 := (VastitasKernel.SmoothRuntime.intPoint [(3 : Int)]); (let v_21 := (VastitasKernel.SmoothRuntime.Program.compose (VastitasKernel.SmoothRuntime.Program.primitive map_1) (VastitasKernel.SmoothRuntime.Program.primitive map_0)); (let v_22 := (VastitasKernel.SmoothRuntime.linearize v_21 v_20); (let v_23 := (let v_97 := v_20; (let v_98 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(1 : Int)]); (let v_99 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_97); (let v_100 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_99); (f_8 v_97 v_99 v_100 v_98))))); (let v_24 := (let v_101 := v_20; (let v_102 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(2 : Int)]); (let v_103 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_101); (let v_104 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_103); (f_9 v_101 v_103 v_104 v_102))))); (let v_27 := (let v_25 := v_21; (let v_26 := v_20; (f_1 v_25 v_26))); (let v_28 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(1 : Int)]); (let v_95 := ((((((((((((let v_32 := (let v_29 := v_23; (let v_30 := v_20; (let v_31 := (12 : Int); (f_6 v_29 v_30 v_31)))); (let v_33 := (1 : Int); (f_5 v_32 v_33))) + (let v_37 := (let v_34 := v_24; (let v_35 := v_20; (let v_36 := (24 : Int); (f_6 v_34 v_35 v_36)))); (let v_38 := (2 : Int); (f_5 v_37 v_38)))) + (let v_39 := (VastitasKernel.SmoothRuntime.fiberEqual v_23 (let v_105 := v_20; (let v_106 := v_28; (let v_107 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_105); (let v_108 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_107); (f_10 v_105 v_107 v_108 v_106)))))); (let v_40 := (4 : Int); (f_5 v_39 v_40)))) + (let v_46 := (let v_43 := (let v_41 := v_22; (let v_42 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(3 : Int)]); (f_0 v_41 v_42))); (let v_44 := v_20; (let v_45 := (36 : Int); (f_6 v_43 v_44 v_45)))); (let v_47 := (8 : Int); (f_5 v_46 v_47)))) + (let v_50 := (VastitasKernel.SmoothRuntime.fiberEqual (let v_48 := v_22; (let v_49 := v_28; (f_0 v_48 v_49))) v_23); (let v_51 := (16 : Int); (f_5 v_50 v_51)))) + (let v_52 := (!(VastitasKernel.SmoothRuntime.fiberAt (let v_109 := v_20; (let v_110 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(17 : Int)]) [(1 : Int)]); (let v_111 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_109); (let v_112 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_111); (f_11 v_109 v_111 v_112 v_110))))) v_20)); (let v_53 := (32 : Int); (f_5 v_52 v_53)))) + (let v_56 := (!(VastitasKernel.SmoothRuntime.fiberAt (let v_54 := v_22; (let v_55 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(17 : Int)]) [(1 : Int)]); (f_0 v_54 v_55))) v_20)); (let v_57 := (64 : Int); (f_5 v_56 v_57)))) + (let v_61 := (let v_58 := (VastitasKernel.SmoothRuntime.backward v_27 v_28); (let v_59 := v_20; (let v_60 := (12 : Int); (f_6 v_58 v_59 v_60)))); (let v_62 := (128 : Int); (f_5 v_61 v_62)))) + (let v_69 := (let v_66 := (let v_63 := true; (let v_64 := v_20; (let v_65 := v_28; (f_2 v_63 v_64 v_65)))); (let v_67 := v_20; (let v_68 := (12 : Int); (f_6 v_66 v_67 v_68)))); (let v_70 := (256 : Int); (f_5 v_69 v_70)))) + (let v_77 := (let v_74 := (let v_71 := false; (let v_72 := v_20; (let v_73 := v_28; (f_2 v_71 v_72 v_73)))); (let v_75 := v_20; (let v_76 := (6 : Int); (f_6 v_74 v_75 v_76)))); (let v_78 := (512 : Int); (f_5 v_77 v_78)))) + (let v_85 := (let v_82 := (let v_79 := true; (let v_80 := v_20; (let v_81 := v_28; (f_4 v_79 v_80 v_81)))); (let v_83 := v_20; (let v_84 := (12 : Int); (f_6 v_82 v_83 v_84)))); (let v_86 := (1024 : Int); (f_5 v_85 v_86)))) + (let v_93 := (let v_90 := (let v_87 := false; (let v_88 := v_20; (let v_89 := v_28; (f_4 v_87 v_88 v_89)))); (let v_91 := v_20; (let v_92 := (6 : Int); (f_6 v_90 v_91 v_92)))); (let v_94 := (2048 : Int); (f_5 v_93 v_94)))); (let v_96 := v_95; (if (v_95 == (0 : Int)) then (0 : Int) else (1 : Int)))))))))))

end VastitasGenerated

open VastitasGenerated in
def main : IO UInt32 := do
  let v_20 := ((VastitasKernel.SmoothRuntime.intPoint [(3 : Int)]))
  let v_21 := ((VastitasKernel.SmoothRuntime.Program.compose (VastitasKernel.SmoothRuntime.Program.primitive map_1) (VastitasKernel.SmoothRuntime.Program.primitive map_0)))
  let v_22 := ((VastitasKernel.SmoothRuntime.linearize v_21 v_20))
  let v_23 := ((let v_97 := v_20; (let v_98 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(1 : Int)]); (let v_99 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_97); (let v_100 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_99); (f_8 v_97 v_99 v_100 v_98))))))
  let v_24 := ((let v_101 := v_20; (let v_102 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(2 : Int)]); (let v_103 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_101); (let v_104 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_103); (f_9 v_101 v_103 v_104 v_102))))))
  let v_27 := ((let v_25 := v_21; (let v_26 := v_20; (f_1 v_25 v_26))))
  let v_28 := ((VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(1 : Int)]))
  let v_95 := (((((((((((((let v_32 := (let v_29 := v_23; (let v_30 := v_20; (let v_31 := (12 : Int); (f_6 v_29 v_30 v_31)))); (let v_33 := (1 : Int); (f_5 v_32 v_33))) + (let v_37 := (let v_34 := v_24; (let v_35 := v_20; (let v_36 := (24 : Int); (f_6 v_34 v_35 v_36)))); (let v_38 := (2 : Int); (f_5 v_37 v_38)))) + (let v_39 := (VastitasKernel.SmoothRuntime.fiberEqual v_23 (let v_105 := v_20; (let v_106 := v_28; (let v_107 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_105); (let v_108 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_107); (f_10 v_105 v_107 v_108 v_106)))))); (let v_40 := (4 : Int); (f_5 v_39 v_40)))) + (let v_46 := (let v_43 := (let v_41 := v_22; (let v_42 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(3 : Int)]); (f_0 v_41 v_42))); (let v_44 := v_20; (let v_45 := (36 : Int); (f_6 v_43 v_44 v_45)))); (let v_47 := (8 : Int); (f_5 v_46 v_47)))) + (let v_50 := (VastitasKernel.SmoothRuntime.fiberEqual (let v_48 := v_22; (let v_49 := v_28; (f_0 v_48 v_49))) v_23); (let v_51 := (16 : Int); (f_5 v_50 v_51)))) + (let v_52 := (!(VastitasKernel.SmoothRuntime.fiberAt (let v_109 := v_20; (let v_110 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(17 : Int)]) [(1 : Int)]); (let v_111 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_109); (let v_112 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_111); (f_11 v_109 v_111 v_112 v_110))))) v_20)); (let v_53 := (32 : Int); (f_5 v_52 v_53)))) + (let v_56 := (!(VastitasKernel.SmoothRuntime.fiberAt (let v_54 := v_22; (let v_55 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(17 : Int)]) [(1 : Int)]); (f_0 v_54 v_55))) v_20)); (let v_57 := (64 : Int); (f_5 v_56 v_57)))) + (let v_61 := (let v_58 := (VastitasKernel.SmoothRuntime.backward v_27 v_28); (let v_59 := v_20; (let v_60 := (12 : Int); (f_6 v_58 v_59 v_60)))); (let v_62 := (128 : Int); (f_5 v_61 v_62)))) + (let v_69 := (let v_66 := (let v_63 := true; (let v_64 := v_20; (let v_65 := v_28; (f_2 v_63 v_64 v_65)))); (let v_67 := v_20; (let v_68 := (12 : Int); (f_6 v_66 v_67 v_68)))); (let v_70 := (256 : Int); (f_5 v_69 v_70)))) + (let v_77 := (let v_74 := (let v_71 := false; (let v_72 := v_20; (let v_73 := v_28; (f_2 v_71 v_72 v_73)))); (let v_75 := v_20; (let v_76 := (6 : Int); (f_6 v_74 v_75 v_76)))); (let v_78 := (512 : Int); (f_5 v_77 v_78)))) + (let v_85 := (let v_82 := (let v_79 := true; (let v_80 := v_20; (let v_81 := v_28; (f_4 v_79 v_80 v_81)))); (let v_83 := v_20; (let v_84 := (12 : Int); (f_6 v_82 v_83 v_84)))); (let v_86 := (1024 : Int); (f_5 v_85 v_86)))) + (let v_93 := (let v_90 := (let v_87 := false; (let v_88 := v_20; (let v_89 := v_28; (f_4 v_87 v_88 v_89)))); (let v_91 := v_20; (let v_92 := (6 : Int); (f_6 v_90 v_91 v_92)))); (let v_94 := (2048 : Int); (f_5 v_93 v_94)))))
  let v_96 := (v_95)
  IO.eprintln ("failures" ++ " = " ++ (toString v_96))
  pure (UInt32.ofNat (Int.toNat (Int.emod ((if (v_95 == (0 : Int)) then (0 : Int) else (1 : Int))) 256)))
