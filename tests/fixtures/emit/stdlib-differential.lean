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

def matrix_0 : VastitasKernel.SmoothRuntime.Matrix :=
  ([[(mkRat (2 : Int) 1), (mkRat (1 : Int) 1)], [(mkRat (1 : Int) 1), (mkRat (1 : Int) 1)]] : VastitasKernel.SmoothRuntime.Matrix)

def matrix_1 : VastitasKernel.SmoothRuntime.Matrix :=
  ([[(mkRat (1 : Int) 1), (mkRat (-1 : Int) 1)], [(mkRat (-1 : Int) 1), (mkRat (2 : Int) 1)]] : VastitasKernel.SmoothRuntime.Matrix)

def jacobian_0 : List (List VastitasKernel.AlgebraRuntime.Poly) :=
  ([([([(VastitasKernel.AlgebraRuntime.Term.mk [1, 0] (mkRat (2 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly), ([([(VastitasKernel.AlgebraRuntime.Term.mk [0, 0] (mkRat (1 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly)] : List (List VastitasKernel.AlgebraRuntime.Poly))

def jacobian_1 : List (List VastitasKernel.AlgebraRuntime.Poly) :=
  ([([([(VastitasKernel.AlgebraRuntime.Term.mk [0] (mkRat (1 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly), ([(VastitasKernel.AlgebraRuntime.Term.mk [1] (mkRat (2 : Int) 1))] : VastitasKernel.AlgebraRuntime.Poly)] : List VastitasKernel.AlgebraRuntime.Poly)] : List (List VastitasKernel.AlgebraRuntime.Poly))

structure Package_0 where
  witness : VastitasKernel.IndexedRuntime.Object
  field_0 : VastitasKernel.IndexedRuntime.Point

structure Package_1 where
  witness : VastitasKernel.IndexedRuntime.Object
  field_0 : VastitasKernel.IndexedRuntime.Point

def f_31 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : VastitasKernel.SmoothRuntime.Program) (v_3 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (VastitasKernel.SmoothRuntime.pullback VastitasKernel.SmoothRuntime.PullbackMode.saved v_0 v_1 v_3)

def f_32 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_0 v_0 v_1 v_2)

def f_33 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_1 v_0 v_1 v_2)

def f_34 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_0 v_0 v_1 v_2)

def f_35 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : VastitasKernel.SmoothRuntime.Program) (v_3 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_4 := (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_0 v_1 v_2 v_3); (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_1 v_0 v_1 v_4))

def f_36 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_2 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_0); (let v_3 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_2); (let v_4 := (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_0 v_2 v_3 v_1); (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_1 v_0 v_2 v_4))))

def f_37 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : VastitasKernel.SmoothRuntime.Program) (v_3 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_4 := (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_0 v_1 v_2 v_3); (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_1 v_0 v_1 v_4))

def f_38 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) (v_2 : VastitasKernel.SmoothRuntime.Program) (v_3 : (Option VastitasKernel.SmoothRuntime.Fiber)) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (let v_4 := (VastitasKernel.SmoothRuntime.jacobianStep 1 jacobian_0 v_1 v_2 v_3); (VastitasKernel.SmoothRuntime.jacobianStep 2 jacobian_1 v_0 v_1 v_4))

def f_15 (v_26 : Bool) (v_27 : Int) : Int :=
  (if v_26 then (0 : Int) else v_27)

def f_16 (v_28 : (Prod Int Int)) (v_29 : Int) (v_30 : Int) : Bool :=
  (((Prod.fst v_28) == v_29) && ((Prod.snd v_28) == v_30))

def f_17 (v_0 : VastitasKernel.SmoothRuntime.Program) (v_1 : VastitasKernel.SmoothRuntime.Program) : (Option VastitasKernel.SmoothRuntime.Fiber) :=
  (VastitasKernel.SmoothRuntime.sharp matrix_1 (let v_2 := v_1; (let v_4 := (VastitasKernel.SmoothRuntime.applyPoint v_0 v_2); (let v_3 := (VastitasKernel.SmoothRuntime.vector v_4 [(1 : Int)]); (f_31 v_0 v_2 v_4 v_3)))))

def f_18 : Int :=
  (let v_59 := (VastitasKernel.SmoothRuntime.intPoint [(3 : Int)]); (let v_60 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(1 : Int)]); (let v_61 := (VastitasKernel.SmoothRuntime.Program.compose (VastitasKernel.SmoothRuntime.Program.primitive map_1) (VastitasKernel.SmoothRuntime.Program.primitive map_0)); (let v_62 := (let v_113 := v_59; (let v_114 := (let v_110 := (VastitasKernel.SmoothRuntime.Program.compose (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_59); (let v_111 := v_60; (let v_112 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_110); (f_32 v_110 v_112 v_111)))); (let v_115 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_113); (f_33 v_113 v_115 v_114)))); (let v_63 := (VastitasKernel.SmoothRuntime.intPoint [(1 : Int), (2 : Int)]); (let v_64 := (let v_116 := v_63; (let v_118 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_116); (let v_117 := (VastitasKernel.SmoothRuntime.vector v_118 [(1 : Int)]); (f_34 v_116 v_118 v_117)))); (let v_67 := (let v_65 := (VastitasKernel.SmoothRuntime.Program.primitive map_1); (let v_66 := v_63; (f_17 v_65 v_66))); (let v_108 := (((((((((((let v_71 := (let v_68 := (VastitasKernel.SmoothRuntime.component v_62 0); (let v_69 := (12 : Int); (let v_70 := (1 : Int); (f_16 v_68 v_69 v_70)))); (let v_72 := (1 : Int); (f_15 v_71 v_72))) + (let v_73 := (VastitasKernel.SmoothRuntime.fiberEqual v_62 (let v_119 := v_59; (let v_120 := v_60; (let v_121 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_119); (let v_122 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_121); (f_35 v_119 v_121 v_122 v_120)))))); (let v_74 := (2 : Int); (f_15 v_73 v_74)))) + (let v_75 := (VastitasKernel.SmoothRuntime.fiberAt v_62 v_59); (let v_76 := (3 : Int); (f_15 v_75 v_76)))) + (let v_77 := (VastitasKernel.SmoothRuntime.fiberEqual (let v_123 := v_59; (let v_124 := v_60; (f_36 v_123 v_124))) v_62); (let v_78 := (4 : Int); (f_15 v_77 v_78)))) + (let v_79 := (VastitasKernel.SmoothRuntime.fiberEqual (let v_127 := v_59; (let v_128 := v_60; (let v_129 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_127); (let v_130 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_129); (f_37 v_127 v_129 v_130 v_128))))) v_62); (let v_80 := (5 : Int); (f_15 v_79 v_80)))) + (let v_81 := (!(VastitasKernel.SmoothRuntime.fiberAt (let v_131 := v_59; (let v_132 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(17 : Int)]) [(1 : Int)]); (let v_133 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_131); (let v_134 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_133); (f_38 v_131 v_133 v_134 v_132))))) v_59)); (let v_82 := (6 : Int); (f_15 v_81 v_82)))) + (let v_89 := ((let v_83 := (VastitasKernel.SmoothRuntime.component v_64 0); (let v_84 := (2 : Int); (let v_85 := (1 : Int); (f_16 v_83 v_84 v_85)))) && (let v_86 := (VastitasKernel.SmoothRuntime.component v_64 1); (let v_87 := (1 : Int); (let v_88 := (1 : Int); (f_16 v_86 v_87 v_88))))); (let v_90 := (7 : Int); (f_15 v_89 v_90)))) + (let v_97 := ((let v_91 := (VastitasKernel.SmoothRuntime.component v_67 0); (let v_92 := (1 : Int); (let v_93 := (1 : Int); (f_16 v_91 v_92 v_93)))) && (let v_94 := (VastitasKernel.SmoothRuntime.component v_67 1); (let v_95 := (0 : Int); (let v_96 := (1 : Int); (f_16 v_94 v_95 v_96))))); (let v_98 := (8 : Int); (f_15 v_97 v_98)))) + (let v_99 := (VastitasKernel.SmoothRuntime.fiberEqual (VastitasKernel.SmoothRuntime.flat matrix_0 v_67) v_64); (let v_100 := (9 : Int); (f_15 v_99 v_100)))) + (let v_104 := (let v_101 := (VastitasKernel.SmoothRuntime.pairing v_64 v_67); (let v_102 := (2 : Int); (let v_103 := (1 : Int); (f_16 v_101 v_102 v_103)))); (let v_105 := (10 : Int); (f_15 v_104 v_105)))) + (let v_106 := (VastitasKernel.SmoothRuntime.fiberEqual v_67 (VastitasKernel.SmoothRuntime.vector v_63 [(1 : Int), (0 : Int)])); (let v_107 := (11 : Int); (f_15 v_106 v_107)))); (let v_109 := v_108; (if (v_108 == (0 : Int)) then (0 : Int) else (1 : Int)))))))))))

end VastitasGenerated

open VastitasGenerated in
def main : IO UInt32 := do
  let v_59 := ((VastitasKernel.SmoothRuntime.intPoint [(3 : Int)]))
  let v_60 := ((VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(18 : Int)]) [(1 : Int)]))
  let v_61 := ((VastitasKernel.SmoothRuntime.Program.compose (VastitasKernel.SmoothRuntime.Program.primitive map_1) (VastitasKernel.SmoothRuntime.Program.primitive map_0)))
  let v_62 := ((let v_113 := v_59; (let v_114 := (let v_110 := (VastitasKernel.SmoothRuntime.Program.compose (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_59); (let v_111 := v_60; (let v_112 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_110); (f_32 v_110 v_112 v_111)))); (let v_115 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_113); (f_33 v_113 v_115 v_114)))))
  let v_63 := ((VastitasKernel.SmoothRuntime.intPoint [(1 : Int), (2 : Int)]))
  let v_64 := ((let v_116 := v_63; (let v_118 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_116); (let v_117 := (VastitasKernel.SmoothRuntime.vector v_118 [(1 : Int)]); (f_34 v_116 v_118 v_117)))))
  let v_67 := ((let v_65 := (VastitasKernel.SmoothRuntime.Program.primitive map_1); (let v_66 := v_63; (f_17 v_65 v_66))))
  let v_108 := ((((((((((((let v_71 := (let v_68 := (VastitasKernel.SmoothRuntime.component v_62 0); (let v_69 := (12 : Int); (let v_70 := (1 : Int); (f_16 v_68 v_69 v_70)))); (let v_72 := (1 : Int); (f_15 v_71 v_72))) + (let v_73 := (VastitasKernel.SmoothRuntime.fiberEqual v_62 (let v_119 := v_59; (let v_120 := v_60; (let v_121 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_119); (let v_122 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_121); (f_35 v_119 v_121 v_122 v_120)))))); (let v_74 := (2 : Int); (f_15 v_73 v_74)))) + (let v_75 := (VastitasKernel.SmoothRuntime.fiberAt v_62 v_59); (let v_76 := (3 : Int); (f_15 v_75 v_76)))) + (let v_77 := (VastitasKernel.SmoothRuntime.fiberEqual (let v_123 := v_59; (let v_124 := v_60; (f_36 v_123 v_124))) v_62); (let v_78 := (4 : Int); (f_15 v_77 v_78)))) + (let v_79 := (VastitasKernel.SmoothRuntime.fiberEqual (let v_127 := v_59; (let v_128 := v_60; (let v_129 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_127); (let v_130 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_129); (f_37 v_127 v_129 v_130 v_128))))) v_62); (let v_80 := (5 : Int); (f_15 v_79 v_80)))) + (let v_81 := (!(VastitasKernel.SmoothRuntime.fiberAt (let v_131 := v_59; (let v_132 := (VastitasKernel.SmoothRuntime.vector (VastitasKernel.SmoothRuntime.intPoint [(17 : Int)]) [(1 : Int)]); (let v_133 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_0) v_131); (let v_134 := (VastitasKernel.SmoothRuntime.applyPoint (VastitasKernel.SmoothRuntime.Program.primitive map_1) v_133); (f_38 v_131 v_133 v_134 v_132))))) v_59)); (let v_82 := (6 : Int); (f_15 v_81 v_82)))) + (let v_89 := ((let v_83 := (VastitasKernel.SmoothRuntime.component v_64 0); (let v_84 := (2 : Int); (let v_85 := (1 : Int); (f_16 v_83 v_84 v_85)))) && (let v_86 := (VastitasKernel.SmoothRuntime.component v_64 1); (let v_87 := (1 : Int); (let v_88 := (1 : Int); (f_16 v_86 v_87 v_88))))); (let v_90 := (7 : Int); (f_15 v_89 v_90)))) + (let v_97 := ((let v_91 := (VastitasKernel.SmoothRuntime.component v_67 0); (let v_92 := (1 : Int); (let v_93 := (1 : Int); (f_16 v_91 v_92 v_93)))) && (let v_94 := (VastitasKernel.SmoothRuntime.component v_67 1); (let v_95 := (0 : Int); (let v_96 := (1 : Int); (f_16 v_94 v_95 v_96))))); (let v_98 := (8 : Int); (f_15 v_97 v_98)))) + (let v_99 := (VastitasKernel.SmoothRuntime.fiberEqual (VastitasKernel.SmoothRuntime.flat matrix_0 v_67) v_64); (let v_100 := (9 : Int); (f_15 v_99 v_100)))) + (let v_104 := (let v_101 := (VastitasKernel.SmoothRuntime.pairing v_64 v_67); (let v_102 := (2 : Int); (let v_103 := (1 : Int); (f_16 v_101 v_102 v_103)))); (let v_105 := (10 : Int); (f_15 v_104 v_105)))) + (let v_106 := (VastitasKernel.SmoothRuntime.fiberEqual v_67 (VastitasKernel.SmoothRuntime.vector v_63 [(1 : Int), (0 : Int)])); (let v_107 := (11 : Int); (f_15 v_106 v_107)))))
  let v_109 := (v_108)
  IO.eprintln ("failures" ++ " = " ++ (toString v_109))
  pure (UInt32.ofNat (Int.toNat (Int.emod ((if (v_108 == (0 : Int)) then (0 : Int) else (1 : Int))) 256)))
