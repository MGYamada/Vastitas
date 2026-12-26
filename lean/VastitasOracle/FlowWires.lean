import VastitasOracle.FlowSections
import VastitasOracle.Support

set_option autoImplicit false
namespace VastitasOracle.FlowWires
open VastitasKernel.LLVM ExactFlow Framing

/-- For a fixed source/destination pair the scan of all blocks changes its
entry exactly at one index. No ordering between the two indices is needed. -/
private theorem query {α σ β : Type} (step : σ → α × Nat → σ) (get : σ → β)
    (atIndex : β → α → β) (i : Nat)
    (off : ∀ s x j, j ≠ i → get (step s (x,j)) = get s)
    (hit : ∀ s x, get (step s (x,i)) = atIndex (get s) x)
    (xs : List α) (x : α) (h : xs[i]? = some x) (init : σ) :
    get (xs.zipIdx.foldl step init) = atIndex (get init) x := by
  have past : ∀ (ys : List α) (k : Nat) (s : σ), i < k →
      get ((ys.zipIdx k).foldl step s) = get s := by
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons y ys ih =>
      intro k s lt
      rw [List.zipIdx_cons, List.foldl_cons, ih _ _ (by omega), off _ _ _ (by omega)]
  suffices ∀ (ys : List α) (k n : Nat) (s : σ), k + n = i → ys[n]? = some x →
      get ((ys.zipIdx k).foldl step s) = atIndex (get s) x from
    this xs 0 i init (by simp) h
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    intro k n s add at_
    rw [List.zipIdx_cons,List.foldl_cons]
    cases n with
    | zero =>
      simp at add at_
      subst y k
      rw [past _ _ _ (by omega),hit]
    | succ n =>
      rw [ih _ n _ (by omega) at_,off _ _ _ (by omega)]

abbrev Row := List (Nat × Array Nat)

def onlySource (src : Nat) (r : Row) :=
  r.filterMap fun t => if t.1 = src then some t.2 else none

private def incomingStep (a : Incoming) (v : Block × Nat) :=
  v.1.exit.edges.foldl (fun xs e => xs.modify e.dest fun l => (v.2,e.args.toArray) :: l) a

theorem predecessors_eq (f : Func) :
    predecessors f = (f.blocks.toList.zipIdx.foldl incomingStep (Array.replicate f.blocks.size [])).map
      List.reverse := by
  simp [predecessors]
  rfl

private def old (src dst : Nat) (a : Incoming) :=
  (a[dst]?).map (fun r => (onlySource src r).reverse)

private def picked (dst : Nat) (es : List Edge) :=
  es.filterMap fun e => if e.dest = dst then some e.args.toArray else none

private theorem contributions (src dst j : Nat) (es : List Edge) (a : Incoming) :
    old src dst (es.foldl (fun xs e => xs.modify e.dest fun l => (j,e.args.toArray) :: l) a) =
      (old src dst a).map fun prev => prev ++ (if j = src then picked dst es else []) := by
  induction es generalizing a with
  | nil => simp [picked]
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    unfold old
    rw [Array.getElem?_modify]
    by_cases h : e.dest = dst <;> by_cases k : j = src <;>
      simp [picked,h,k,onlySource,Option.map_map,Function.comp_def,List.append_assoc]

/-- At most one leg from a given predecessor to a given target. -/
def Distinct (b : Block) : Prop :=
  match b.exit with
  | .branch _ y n | .invoke _ y n => y.dest ≠ n.dest
  | _ => True

private theorem one_leg {b : Block} {e : Edge}
    (d : Distinct b) (mem : e ∈ b.exit.edges) : picked e.dest b.exit.edges = [e.args.toArray] := by
  unfold Distinct at d
  cases h : b.exit <;> rw [h] at d mem <;> simp only [Exit.edges,List.mem_cons,
    List.not_mem_nil,or_false] at mem <;> try contradiction
  · subst e; simp [picked,Exit.edges]
  all_goals simp only at d
  all_goals rcases mem with rfl|rfl <;> simp [picked,Exit.edges,d,Ne.symm d]

/-- Exactly the vector of arguments supplied by the edge is present in
the printer's incoming array, including for a back edge or either invoke exit. -/
theorem incoming {f : Func} {src : Nat} {b : Block} {e : Edge}
    (source : f.blocks[src]? = some b) (distinct : Distinct b) (mem : e ∈ b.exit.edges)
    (lt : e.dest < f.blocks.size) :
    onlySource src ((predecessors f)[e.dest]?.getD []) = [e.args.toArray] := by
  have eq := query incomingStep (old src e.dest)
    (fun s b => s.map (fun prev => prev ++ picked e.dest b.exit.edges)) src
    (by intro s x j ne; unfold incomingStep; simpa [ne] using contributions src e.dest j x.exit.edges s)
    (by intro s x; unfold incomingStep; simpa using contributions src e.dest src x.exit.edges s)
    f.blocks.toList b (by simpa using source) (Array.replicate f.blocks.size [])
  rw [one_leg distinct mem] at eq
  rw [predecessors_eq, Array.getElem?_map]
  unfold old at eq
  simp only [Array.getElem?_replicate, lt, ↓reduceIte, Option.map_some] at eq
  generalize (f.blocks.toList.zipIdx.foldl incomingStep (Array.replicate f.blocks.size []))[e.dest]? = o at *
  cases o <;> simp [onlySource] at eq ⊢
  exact eq

/-- The update performed by one decoded leg of one phi instruction. -/
def write (dst slot : Nat) (w : PhiInputs) (leg : Nat × Array Nat) : PhiInputs :=
  let k := (leg.1,dst)
  w.insert k ((w.getD k #[]).push (leg.2[slot]?.getD 0))

def wire (src dst : Nat) (w : PhiInputs) := (w.getD (src,dst) #[]).toList

theorem write_row (dst slot src : Nat) (legs : Row) (w : PhiInputs) :
    wire src dst (legs.foldl (write dst slot) w) =
      wire src dst w ++ (onlySource src legs).map (fun a => a[slot]?.getD 0) := by
  induction legs generalizing w with
  | nil => simp [onlySource]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    by_cases hx : x.1 = src <;> simp [wire,write,onlySource,Std.HashMap.getD_insert,hx]

private theorem write_other {dst j : Nat} (ne : j ≠ dst) (src slot : Nat)
    (legs : Row) (w : PhiInputs) :
    wire src dst (legs.foldl (write j slot) w) = wire src dst w := by
  induction legs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp [wire,write,Std.HashMap.getD_insert,ne]

/-- Process exactly the legs of the printer, first by parameter and then by
predecessor in the order computed by predecessors. Block zero has no phis. -/
def collect (f : Func) (w : PhiInputs) (v : Block × Nat) : PhiInputs :=
  if v.2 == 0 then w else
  let legs := (predecessors f)[v.2]?.getD []
  v.1.params.zipIdx.foldl (fun acc t => legs.foldl (write v.2 t.2) acc) w

private theorem collect_other (f : Func) (w : PhiInputs) (src dst j : Nat)
    (b : Block) (ne : j ≠ dst) :
    wire src dst (collect f w (b,j)) = wire src dst w := by
  unfold collect
  split
  · rfl
  · dsimp only
    generalize b.params.zipIdx = pars
    induction pars generalizing w with
    | nil => rfl
    | cons t ts ih => rw [List.foldl_cons,ih,write_other ne]

private theorem collect_hit (f : Func) (w : PhiInputs) (src dst : Nat) (b : Block)
    (args : List Nat) (pos : dst ≠ 0)
    (h : onlySource src ((predecessors f)[dst]?.getD []) = [args.toArray]) :
    wire src dst (collect f w (b,dst)) =
      wire src dst w ++ (List.range b.params.length).map (fun i => args[i]?.getD 0) := by
  simp only [collect,beq_iff_eq,pos,↓reduceIte]
  rw [List.range_eq_range',← List.zipIdx_map_snd,List.map_map]
  generalize b.params.zipIdx = pars
  induction pars generalizing w with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih,write_row,h]
    simp

def WellWired (f : Func) : Prop :=
  ∀ (i : Nat) (b : Block), f.blocks[i]? = some b → Distinct b ∧
    ∀ e ∈ b.exit.edges, e.dest ≠ 0 ∧ ∃ t, f.blocks[e.dest]? = some t ∧ t.params.length = e.args.length

def wiring (f : Func) : PhiInputs := f.blocks.toList.zipIdx.foldl (collect f) {}

private theorem slots (xs : List Nat) :
    (List.range xs.length).map (fun i => xs[i]?.getD 0) = xs := by
  apply List.ext_getElem
  · simp
  · intro n _ h
    simp [h]

theorem wire_eq (f : Func) (ok : WellWired f) {src : Nat} {b : Block} {e : Edge}
    (source : f.blocks[src]? = some b) (mem : e ∈ b.exit.edges) :
    wire src e.dest (wiring f) = e.args := by
  obtain ⟨d,edges⟩ := ok _ _ source
  obtain ⟨pos,t,hit,len⟩ := edges _ mem
  have rows := incoming source d mem (Array.getElem?_eq_some_iff.mp hit).choose
  have result := query (collect f) (wire src e.dest)
    (fun prev b => prev ++ (List.range b.params.length).map (fun i => e.args[i]?.getD 0))
    e.dest (fun s x j ne => collect_other f s src e.dest j x ne)
    (fun s x => collect_hit f s src e.dest x e.args pos rows)
    f.blocks.toList t (by simpa using hit) {}
  unfold wiring
  rw [result,len,slots]
  simp [wire,Std.HashMap.getD_empty]

/-- The parser assigns empty arguments until the final pass. -/
def loose (b : Block) : Block := connect {} 0 b

theorem reconnect (f : Func) (ok : WellWired f) :
    (f.blocks.map loose).mapIdx (connect (wiring f)) = f.blocks := by
  apply Array.ext (by simp)
  intro i _ h
  rw [Array.getElem_mapIdx, Array.getElem_map]
  have attach := connect_edges (wiring f) i f.blocks[i]
    (fun _ he => wire_eq f ok (Array.getElem?_eq_getElem h) he)
  refine Eq.trans ?_ attach
  unfold loose connect
  cases f.blocks[i].exit <;> rfl

/-- If each block reader returns its unconnected block and appends the
printed phi legs, the block loop returns precisely the input function after
the connect pass. The scan below works for arbitrary local step functions. -/
theorem scan (f : Func) (step : String → State → Option (ForInStep State))
    (txt : Block × Nat → String) (vs : List (Block × Nat)) (a : Array Block) (w : PhiInputs)
    (localStep : ∀ v ∈ vs, ∀ (bs : Array Block) (ws : PhiInputs), bs.size = v.2 →
      step (txt v) (bs,ws) = some (.yield (bs.push (loose v.1), collect f ws v)))
    (ordered : vs.map Prod.snd = List.range' a.size vs.length) :
    Steps step (vs.map txt) (a,w)
      (a ++ (vs.map (loose ∘ Prod.fst)).toArray, vs.foldl (collect f) w) := by
  induction vs generalizing a w with
  | nil => simpa using (Steps.nil : Steps step [] (a,w) (a,w))
  | cons v vs ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ] at ordered
    obtain ⟨eq,ord⟩ := List.cons.inj ordered
    rw [List.map_cons, List.foldl_cons,List.map_cons,List.toArray_cons,
      ← Array.append_assoc, ← Array.push_eq_append]
    refine .cons (localStep v (by simp) _ _ eq.symm) (ih _ _ ?_ ?_)
    · exact fun t ht => localStep t (List.mem_cons_of_mem _ ht)
    · simpa [Array.size_push] using ord

theorem scan_all (f : Func) (step : String → State → Option (ForInStep State))
    (txt : Block × Nat → String)
    (localStep : ∀ v ∈ f.blocks.toList.zipIdx, ∀ (bs : Array Block) (ws : PhiInputs), bs.size = v.2 →
      step (txt v) (bs,ws) = some (.yield (bs.push (loose v.1), collect f ws v))) :
    Steps step (f.blocks.toList.zipIdx.map txt) (#[],{}) (f.blocks.map loose, wiring f) := by
  have h := scan f step txt _ #[] {} localStep (by simp [List.zipIdx_map_snd])
  rw [← List.map_map,List.zipIdx_map_fst] at h
  rw [← Array.toList_map (xs := f.blocks),Array.toArray_toList (xs := f.blocks.map loose)] at h
  simpa [wiring] using h

theorem blocks (f : Func) (ok : WellWired f) (c : Scanned) (fn : Nat)
    (txt : Block × Nat → String)
    (reads : ∀ v ∈ f.blocks.toList.zipIdx, ∀ w : PhiInputs,
      readBlock c.1 c.2 fn v.2 (txt v) w = some (loose v.1,collect f w v)) :
    ∃ st : State, Steps (blockStep c fn) (f.blocks.toList.zipIdx.map txt) (#[],{}) st ∧
      st.1.mapIdx (connect st.2) = f.blocks := by
  refine ⟨_,scan_all f (blockStep c fn) txt ?localStep,reconnect f ok⟩
  intro v hv bs ws hbs
  simp [blockStep,hbs,reads v hv]

/-- Parameters of all printed incoming legs are supplied by actual edges. -/
theorem predecessors_all (f : Func) (i : Nat) (p : Nat × Array Nat → Prop)
    (base : ∀ src b, f.blocks[src]? = some b → ∀ e ∈ b.exit.edges, p (src,e.args.toArray)) :
    ∀ l ∈ (predecessors f)[i]?.getD [], p l := by
  let inv (a : Incoming) := ∀ l ∈ a[i]?.getD [], p l
  have step (a : Incoming) (v : Block × Nat) (hv : v ∈ f.blocks.toList.zipIdx)
      (ha : inv a) : inv (incomingStep a v) := by
    rcases v with ⟨b,src⟩
    have hit : f.blocks[src]? = some b := by simpa [List.mk_mem_zipIdx_iff_getElem?] using hv
    have h := base _ _ hit
    simp only [incomingStep]
    generalize b.exit.edges = es at h ⊢
    induction es generalizing a with
    | nil => exact ha
    | cons e es ih =>
      apply ih _ _ (fun _ m => h _ (.tail _ m))
      unfold inv at ha ⊢
      rw [Array.getElem?_modify]
      split
      · cases he : a[i]? <;> simp [he] at ha ⊢
        exact ⟨h _ (.head _),ha⟩
      · exact ha
  have checked : ∀ (vs : List (Block × Nat)), (∀ v ∈ vs, v ∈ f.blocks.toList.zipIdx) →
      ∀ a, inv a → inv (vs.foldl incomingStep a) := by
    intro vs
    induction vs with
    | nil => exact fun _ _ h => h
    | cons v vs ih =>
      intro sub a ha
      exact ih (fun _ m => sub _ (.tail _ m)) _ (step _ _ (sub v (.head _)) ha)
  rw [predecessors_eq,Array.getElem?_map]
  have init : inv (Array.replicate f.blocks.size []) := by
    unfold inv
    rw [Array.getElem?_replicate]
    split <;> simp
  have out := checked _ (fun _ h => h) _ init
  unfold inv at out
  generalize (f.blocks.toList.zipIdx.foldl incomingStep (Array.replicate f.blocks.size []))[i]? = o at *
  cases o <;> simp_all
end VastitasOracle.FlowWires
