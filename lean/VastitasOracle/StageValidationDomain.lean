import VastitasOracle.StageValidation
import VastitasOracle.CallFunction
import VastitasOracle.DispatchFunction

set_option autoImplicit false

/-! Stage validators for functions over finite domains (#752).

A static call takes a tag of its input carrier, and each method of an
assembled Boolean family takes a Bool. The validators run at every point of
the domain. The modeled LLVM functions take and return ABI words: the ordinal
of a tag in its carrier's declared tag list. The observation at the LLVM level
reads a returned word back as the tag at that ordinal. -/
namespace VastitasOracle.StageValidation
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open VastitasKernel.Indexed.Core.Semantics

/-- Read an ABI word as the tag at that ordinal of a declared tag list. -/
def decode (tags : List String) (c : FiniteSort) (w : UInt32) : Option Value :=
  tags[w.toNat]?.map (.finiteTag c)

/-- Each declared tag with its ABI word. -/
def words (tags : List String) : List (String × UInt32) :=
  tags.zipIdx.map fun x => (x.1, x.2.toUInt32)

/-- The word that the modeled forwarding function returns for an argument word. -/
def forwardModel (word : UInt32) : Observer ForwardCall.Module UInt32 :=
  total fun m => some (ForwardCall.evaluate m .forward word)

private theorem word_toNat {n : Nat} (h : n < 4096) : n.toUInt32.toNat = n := by
  simp; omega

private theorem mem_words {tags : List String} {word : UInt32} {key : String}
    (h : tags[word.toNat]? = some key) : (key, word) ∈ words tags := by
  exact List.mem_map.mpr ⟨(key, word.toNat), List.mem_zipIdx_iff_getElem?.mpr h, by simp⟩

private theorem of_mem_words {tags : List String} (bound : tags.length ≤ 4096) {x : String × UInt32}
    (h : x ∈ words tags) : tags[x.2.toNat]? = some x.1 := by
  obtain ⟨⟨key, i⟩, hi, rfl⟩ := List.mem_map.mp h
  have at' := List.mem_zipIdx_iff_getElem?.mp hi
  have lt : i < 4096 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at').1 bound
  simpa [word_toNat lt] using at'

/-! ## Static calls -/

section StaticCall
variable {json : Lean.Json} {req : ResourceSource.Wire.CheckedInput json false}
  {l f : Namespace.FunctionId} {header : TargetHeader}

/-- The argument list of a static call at an input tag. -/
def callInput (a : LLVM.CallFunction.Artifact req l f header) (key : String) : List Value :=
  [.finiteTag (.carrier a.leaf.lookup.input) key]

/-- Read a returned word in the output carrier of a static call. -/
def callOutput (a : LLVM.CallFunction.Artifact req l f header) : UInt32 → Option Value :=
  decode a.image.range (.carrier a.leaf.lookup.output)

private theorem domain_bound (a : LLVM.CallFunction.Artifact req l f header) :
    a.image.domain.length ≤ 4096 := a.image.total ▸ a.image.bound

/-- At one input tag all five levels return the same output tag. -/
private theorem call_point (a : LLVM.CallFunction.Artifact req l f header) (bytes : List UInt8)
    (read : ForwardCall.parse bytes = some ⟨a.image.toModule⟩) (word : UInt32) (key : String)
    (atIndex : a.image.domain[word.toNat]? = some key) :
    ∃ o : Value,
      (coreFunction a.caller (callInput a key)).run (UnaryFunction.checkedCore req) 6 = some o ∧
      (midCall .optimization a.optStage.forward.target (callInput a key)).run a.linked.opt 2 = some o ∧
      (midCall .execution a.exeStage.forward.target (callInput a key)).run a.linked.exe 2 = some o ∧
      ((forwardModel word).map (callOutput a)).run ⟨a.image.toModule⟩ 0 = some o ∧
      ((parsed ForwardCall.parse (forwardModel word)).map (callOutput a)).run bytes 0 = some o := by
  obtain ⟨-, tag, name, range, evaluated, core, opt, exe⟩ :=
    CallFunction.correspondence a bytes read word key atIndex 0
  have model : ((forwardModel word).map (callOutput a)).run ⟨a.image.toModule⟩ 0 =
      some (.finiteTag (.carrier a.leaf.lookup.output) name) := by
    simp [Observer.map, forwardModel, total, callOutput, decode, evaluated, word_toNat tag.isLt, range]
  refine ⟨_, ?_, opt, exe, model, ?_⟩
  · simpa [coreFunction, a.parameters.2, bindArguments, callInput] using core
  · simpa [Observer.map, parsed, read] using model

/-- Each stage of a published static call accepts a witness list over every
tag of its input carrier. For every argument word of a declared tag, the
bytes refine the Core caller applied to that tag. -/
theorem call_validated (a : LLVM.CallFunction.Artifact req l f header) (bytes : List UInt8)
    (read : ForwardCall.parse bytes = some ⟨a.image.toModule⟩) :
    (∃ w, validateAt (fun k => coreFunction a.caller (callInput a k))
      (fun k => midCall .optimization a.optStage.forward.target (callInput a k))
      (a.image.domain.map fun k => (k, k)) (UnaryFunction.checkedCore req) a.linked.opt w = true) ∧
    (∃ w, validateAt (fun k => midCall .optimization a.optStage.forward.target (callInput a k))
      (fun k => midCall .execution a.exeStage.forward.target (callInput a k))
      (a.image.domain.map fun k => (k, k)) a.linked.opt a.linked.exe w = true) ∧
    (∃ w, validateAt (fun k => midCall .execution a.exeStage.forward.target (callInput a k))
      (fun word => (forwardModel word).map (callOutput a))
      (words a.image.domain) a.linked.exe ⟨a.image.toModule⟩ w = true) ∧
    (∃ w, validateAt (fun word => (forwardModel word).map (callOutput a))
      (fun word => (parsed ForwardCall.parse (forwardModel word)).map (callOutput a))
      ((words a.image.domain).map fun x => (x.2, x.2)) ⟨a.image.toModule⟩ bytes w = true) ∧
    ∀ (word : UInt32) (key : String), a.image.domain[word.toNat]? = some key →
      Refines (coreFunction a.caller (callInput a key)).Behaves
        ((parsed ForwardCall.parse (forwardModel word)).map (callOutput a)).Behaves
        (UnaryFunction.checkedCore req) bytes := by
  have bound := domain_bound a
  -- A declared tag has a word, and a word of the list has its tag.
  have keyWord : ∀ key ∈ a.image.domain, ∃ word : UInt32, a.image.domain[word.toNat]? = some key := by
    intro key mem
    obtain ⟨i, lt, hi⟩ := List.getElem_of_mem mem
    exact ⟨i.toUInt32, by rw [word_toNat (by omega), List.getElem?_eq_getElem lt, hi]⟩
  have v1 : validateAt (fun k => coreFunction a.caller (callInput a k))
      (fun k => midCall .optimization a.optStage.forward.target (callInput a k))
      (a.image.domain.map fun k => (k, k)) (UnaryFunction.checkedCore req) a.linked.opt
      ((a.image.domain.map fun k => (k, k)).map fun p =>
        ⟨6, 2, ((coreFunction a.caller (callInput a p.1)).run (UnaryFunction.checkedCore req) 6).getD .unit⟩) = true := by
    refine validateAt_of_forall _ _ _ _ _ _ fun p hp => ?_
    obtain ⟨key, mem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨word, atIndex⟩ := keyWord key mem
    obtain ⟨o, hc, ho, -⟩ := call_point a bytes read word key atIndex
    exact (validate_iff _ _ _ _ _).mpr ⟨by simp [hc], by simp [hc, ho]⟩
  have v2 : validateAt (fun k => midCall .optimization a.optStage.forward.target (callInput a k))
      (fun k => midCall .execution a.exeStage.forward.target (callInput a k))
      (a.image.domain.map fun k => (k, k)) a.linked.opt a.linked.exe
      ((a.image.domain.map fun k => (k, k)).map fun p =>
        ⟨2, 2, ((midCall .optimization a.optStage.forward.target (callInput a p.1)).run a.linked.opt 2).getD .unit⟩) = true := by
    refine validateAt_of_forall _ _ _ _ _ _ fun p hp => ?_
    obtain ⟨key, mem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨word, atIndex⟩ := keyWord key mem
    obtain ⟨o, -, ho, he, -⟩ := call_point a bytes read word key atIndex
    exact (validate_iff _ _ _ _ _).mpr ⟨by simp [ho], by simp [ho, he]⟩
  have v3 : validateAt (fun k => midCall .execution a.exeStage.forward.target (callInput a k))
      (fun word => (forwardModel word).map (callOutput a))
      (words a.image.domain) a.linked.exe ⟨a.image.toModule⟩
      ((words a.image.domain).map fun p =>
        ⟨2, 0, ((midCall .execution a.exeStage.forward.target (callInput a p.1)).run a.linked.exe 2).getD .unit⟩) = true := by
    refine validateAt_of_forall _ _ _ _ _ _ fun p hp => ?_
    obtain ⟨o, -, -, he, hm, -⟩ := call_point a bytes read p.2 p.1 (of_mem_words bound hp)
    exact (validate_iff _ _ _ _ _).mpr ⟨by simp [he], by simp [he, hm]⟩
  have v4 : validateAt (fun word => (forwardModel word).map (callOutput a))
      (fun word => (parsed ForwardCall.parse (forwardModel word)).map (callOutput a))
      ((words a.image.domain).map fun x => (x.2, x.2)) ⟨a.image.toModule⟩ bytes
      (((words a.image.domain).map fun x => (x.2, x.2)).map fun p =>
        ⟨0, 0, (((forwardModel p.1).map (callOutput a)).run ⟨a.image.toModule⟩ 0).getD .unit⟩) = true := by
    refine validateAt_of_forall _ _ _ _ _ _ fun p hp => ?_
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨o, -, -, -, hm, hb⟩ := call_point a bytes read x.2 x.1 (of_mem_words bound mem)
    exact (validate_iff _ _ _ _ _).mpr ⟨by simp [hm], by simp [hm, hb]⟩
  refine ⟨⟨_, v1⟩, ⟨_, v2⟩, ⟨_, v3⟩, ⟨_, v4⟩, fun word key atIndex => ?_⟩
  have mem : key ∈ a.image.domain := List.mem_of_getElem? atIndex
  have inWords := mem_words atIndex
  have r1 := validateAt_sound _ _ _ _ _ _ v1 (key, key) (List.mem_map_of_mem mem)
  have r2 := validateAt_sound _ _ _ _ _ _ v2 (key, key) (List.mem_map_of_mem mem)
  have r3 := validateAt_sound _ _ _ _ _ _ v3 (key, word) inWords
  have r4 := validateAt_sound _ _ _ _ _ _ v4 (word, word)
    (List.mem_map.mpr ⟨(key, word), inWords, rfl⟩)
  exact ((r1.trans r2).trans r3).trans r4

end StaticCall

/-! ## Assembled Boolean methods -/

/-- The Bool that the method at an index of the modeled module's method list
returns for a Bool input. -/
def methodModel (i : Nat) (b : Bool) : Observer DispatchBool.Module Value :=
  total fun m => ((m.selected :: m.siblings)[i]?).map fun body => .boolean (body.eval b)

/-- Each method with each Bool input, on both sides. -/
def methodPoints {M : Type} (ms : List M) : List ((M × Bool) × (M × Bool)) :=
  ms.flatMap fun v => [((v, true), (v, true)), ((v, false), (v, false))]

/-- Each method with each Bool input, paired with its index in the modeled method list. -/
def modelPoints {M : Type} (ms : List M) : List ((M × Bool) × (Nat × Bool)) :=
  ms.zipIdx.flatMap fun x => [((x.1, true), (x.2, true)), ((x.1, false), (x.2, false))]

/-- Each index of a modeled method list with each Bool input, on both sides. -/
def indexPoints (n : Nat) : List ((Nat × Bool) × (Nat × Bool)) :=
  (List.range n).flatMap fun i => [((i, true), (i, true)), ((i, false), (i, false))]

private theorem mem_bool {X Y : Type} {p : (X × Bool) × (Y × Bool)} {x : X} {y : Y}
    (h : p ∈ [((x, true), (y, true)), ((x, false), (y, false))]) : ∃ b, p = ((x, b), (y, b)) := by
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · exact ⟨false, List.mem_singleton.mp h⟩

section Methods
variable {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}

/-- At one method and Bool input all five levels return the same Bool. -/
private theorem method_point (a : LLVM.DispatchFunction.Artifact req) (header : TargetHeader)
    (bytes : List UInt8) (read : DispatchBool.parse bytes = some (a.toModule header)) (i : Nat)
    (v : LLVM.DispatchSource.Member req a.selection.call.target.owner)
    (at' : (a.selection.selected :: a.selection.siblings)[i]? = some v) (b : Bool) :
    ∃ o : Value,
      (coreFunction v.source [.boolean b]).run (LLVM.ExitFunction.core req) 2 = some o ∧
      (midCall .optimization (LLVM.DispatchFunction.target v) [.boolean b]).run a.linked.opt 1 = some o ∧
      (midCall .execution (LLVM.DispatchFunction.target v) [.boolean b]).run a.linked.exe 1 = some o ∧
      (methodModel i b).run (a.toModule header) 0 = some o ∧
      (parsed DispatchBool.parse (methodModel i b)).run bytes 0 = some o := by
  obtain ⟨core, opt, exe, bodies⟩ :=
    DispatchFunction.method_correspondence a header v (List.mem_of_getElem? at') b 0
  have model : (methodModel i b).run (a.toModule header) 0 = some (.boolean (v.view.body.eval b)) := by
    simp only [methodModel, total]
    rw [bodies, List.getElem?_map, at']
    rfl
  refine ⟨_, ?_, opt, exe, model, by simp [parsed, read, model]⟩
  simpa [coreFunction, v.view.params, bindArguments] using core

/-- Each stage of a published assembled Boolean family accepts a witness list
over every method, the selected one and each nonwinning sibling, at both Bool
inputs. For each method and input, the bytes refine the Core method. -/
theorem methods_validated (a : LLVM.DispatchFunction.Artifact req) (header : TargetHeader)
    (bytes : List UInt8) (read : DispatchBool.parse bytes = some (a.toModule header)) :
    (∃ w, validateAt (fun x => coreFunction x.1.source [.boolean x.2])
      (fun x => midCall .optimization (LLVM.DispatchFunction.target x.1) [.boolean x.2])
      (methodPoints (a.selection.selected :: a.selection.siblings)) (LLVM.ExitFunction.core req) a.linked.opt w = true) ∧
    (∃ w, validateAt (fun x => midCall .optimization (LLVM.DispatchFunction.target x.1) [.boolean x.2])
      (fun x => midCall .execution (LLVM.DispatchFunction.target x.1) [.boolean x.2])
      (methodPoints (a.selection.selected :: a.selection.siblings)) a.linked.opt a.linked.exe w = true) ∧
    (∃ w, validateAt (fun x => midCall .execution (LLVM.DispatchFunction.target x.1) [.boolean x.2])
      (fun x => methodModel x.1 x.2)
      (modelPoints (a.selection.selected :: a.selection.siblings)) a.linked.exe (a.toModule header) w = true) ∧
    (∃ w, validateAt (fun x => methodModel x.1 x.2) (fun x => parsed DispatchBool.parse (methodModel x.1 x.2))
      (indexPoints (a.selection.selected :: a.selection.siblings).length) (a.toModule header) bytes w = true) ∧
    ∀ (i : Nat) (v : LLVM.DispatchSource.Member req a.selection.call.target.owner),
      (a.selection.selected :: a.selection.siblings)[i]? = some v → ∀ b : Bool,
      Refines (coreFunction v.source [.boolean b]).Behaves
        (parsed DispatchBool.parse (methodModel i b)).Behaves (LLVM.ExitFunction.core req) bytes := by
  let ms := a.selection.selected :: a.selection.siblings
  have index : ∀ v ∈ ms, ∃ i, ms[i]? = some v := fun v mem => List.mem_iff_getElem?.mp mem
  have v1 : validateAt (fun x => coreFunction x.1.source [.boolean x.2])
      (fun x => midCall .optimization (LLVM.DispatchFunction.target x.1) [.boolean x.2])
      (methodPoints ms) (LLVM.ExitFunction.core req) a.linked.opt
      ((methodPoints ms).map fun p =>
        ⟨2, 1, ((coreFunction p.1.1.source [.boolean p.1.2]).run (LLVM.ExitFunction.core req) 2).getD .unit⟩) = true := by
    refine validateAt_of_forall _ _ _ _ _ _ fun p hp => ?_
    obtain ⟨v, mem, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, at'⟩ := index v mem
    obtain ⟨b, rfl⟩ := mem_bool hp
    obtain ⟨o, hc, ho, -⟩ := method_point a header bytes read i v at' b
    exact (validate_iff _ _ _ _ _).mpr ⟨by simp [hc], by simp [hc, ho]⟩
  have v2 : validateAt (fun x => midCall .optimization (LLVM.DispatchFunction.target x.1) [.boolean x.2])
      (fun x => midCall .execution (LLVM.DispatchFunction.target x.1) [.boolean x.2])
      (methodPoints ms) a.linked.opt a.linked.exe
      ((methodPoints ms).map fun p =>
        ⟨1, 1, ((midCall .optimization (LLVM.DispatchFunction.target p.1.1) [.boolean p.1.2]).run a.linked.opt 1).getD .unit⟩) = true := by
    refine validateAt_of_forall _ _ _ _ _ _ fun p hp => ?_
    obtain ⟨v, mem, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, at'⟩ := index v mem
    obtain ⟨b, rfl⟩ := mem_bool hp
    obtain ⟨o, -, ho, he, -⟩ := method_point a header bytes read i v at' b
    exact (validate_iff _ _ _ _ _).mpr ⟨by simp [ho], by simp [ho, he]⟩
  have v3 : validateAt (fun x => midCall .execution (LLVM.DispatchFunction.target x.1) [.boolean x.2])
      (fun x => methodModel x.1 x.2) (modelPoints ms) a.linked.exe (a.toModule header)
      ((modelPoints ms).map fun p =>
        ⟨1, 0, ((midCall .execution (LLVM.DispatchFunction.target p.1.1) [.boolean p.1.2]).run a.linked.exe 1).getD .unit⟩) = true := by
    refine validateAt_of_forall _ _ _ _ _ _ fun p hp => ?_
    obtain ⟨x, mem, hp⟩ := List.mem_flatMap.mp hp
    have at' := List.mem_zipIdx_iff_getElem?.mp mem
    obtain ⟨b, rfl⟩ := mem_bool hp
    obtain ⟨o, -, -, he, hm, -⟩ := method_point a header bytes read x.2 x.1 at' b
    exact (validate_iff _ _ _ _ _).mpr ⟨by simp [he], by simp [he, hm]⟩
  have v4 : validateAt (fun x => methodModel x.1 x.2) (fun x => parsed DispatchBool.parse (methodModel x.1 x.2))
      (indexPoints ms.length) (a.toModule header) bytes
      ((indexPoints ms.length).map fun p => ⟨0, 0, ((methodModel p.1.1 p.1.2).run (a.toModule header) 0).getD .unit⟩) = true := by
    refine validateAt_of_forall _ _ _ _ _ _ fun p hp => ?_
    obtain ⟨i, mem, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨v, at'⟩ : ∃ v, ms[i]? = some v :=
      ⟨ms[i]'(List.mem_range.mp mem), List.getElem?_eq_getElem _⟩
    obtain ⟨b, rfl⟩ := mem_bool hp
    obtain ⟨o, -, -, -, hm, hb⟩ := method_point a header bytes read i v at' b
    exact (validate_iff _ _ _ _ _).mpr ⟨by simp [hm], by simp [hm, hb]⟩
  refine ⟨⟨_, v1⟩, ⟨_, v2⟩, ⟨_, v3⟩, ⟨_, v4⟩, fun i v at' b => ?_⟩
  have mem : v ∈ ms := List.mem_of_getElem? at'
  have lt : i < ms.length := (List.getElem?_eq_some_iff.mp at').1
  have pm : ((v, b), (v, b)) ∈ methodPoints ms :=
    List.mem_flatMap.mpr ⟨v, mem, by cases b <;> simp⟩
  have pe : ((v, b), (i, b)) ∈ modelPoints ms :=
    List.mem_flatMap.mpr ⟨(v, i), List.mem_zipIdx_iff_getElem?.mpr at', by cases b <;> simp⟩
  have pb : ((i, b), (i, b)) ∈ indexPoints ms.length :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr lt, by cases b <;> simp⟩
  exact (((validateAt_sound _ _ _ _ _ _ v1 _ pm).trans (validateAt_sound _ _ _ _ _ _ v2 _ pm)).trans
    (validateAt_sound _ _ _ _ _ _ v3 _ pe)).trans (validateAt_sound _ _ _ _ _ _ v4 _ pb)

end Methods

end VastitasOracle.StageValidation
