import Definitions.Def_Foundations_Cascade_ResumeMachine

/-! # Execution law of all three cascade node branches

The job for a keyed cell includes the current block; random and planted
cells supply the starting key for the remaining suffix. Each branch calls
the same bounded cascade implementation.
-/
namespace Foundations.Cascade.CellExecution
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing NMAC PacketChain ShamirRoot
open PacketRoute ResumeRoutes ResumeMachine LazyChildren LazySim GGM GGMHM CacheLookup RedLookup NodeDispatch
abbrev Word := List Bool
abbrev Job := Word × List Word × Cell
def job (j : Job) := encodeTuple [j.1,encodeTuple j.2.1,[(payload j.2.2).1],(payload j.2.2).2]
def answer (r : Word × Cell) := encodeTuple [r.1,SelectCell.bytes r.2]

noncomputable def jobs (p : PRF.Params) (x : Word) (xs : List Word) (a : Word) : Cell → PMF Job
  | .inr (some key) => PMF.pure (key,x::xs,keyedCell key)
  | .inr none => PMF.pure (a,xs,plantedCell)
  | .inl t => (LazyChildren.read p (fun _ _ => []) (fun _ => []) x (.inl t)).map fun r => (r.1,xs,r.2)

theorem entry_ok (N : ℕ) (ts : VTable) (h : (tableWord ts).length≤N) :
    ∀ e∈ts, EntOK (N+1) e :=
  fun e he => Nat.lt_succ_of_le ((field_len (ts.map encE) (encE e) (List.mem_map_of_mem he)).trans h)

theorem child_tag (p : PRF.Params) (x : Word) (ts : Table) (r : Word × Cell)
    (hr : r∈(LazyChildren.read p (fun _ _ => []) (fun _ => []) x (.inl ts)).support) : (payload r.2).1=true := by
  simp only [LazyChildren.read] at hr
  split at hr
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;rfl
  · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;rfl

theorem random_run (p : PRF.Params) (T N : ℕ) (x : Word) (ts : Table) (xs : List Word)
    (ht : ts.length≤T)
    (hi : (encodeTuple [encodeTuple [x,tableWord (children ts)],encodeTuple xs]).length≤N) :
    (readRandom p.keyLen T N).M.run (encodeTuple [encodeTuple [x,tableWord (children ts)],encodeTuple xs]) =
    (jobs p x xs [] (.inl ts)).map job := by
  let d := LazyChildren.read p (fun _ _ => []) (fun _ => []) x (.inl ts)
  let arg := encodeTuple [x,tableWord (children ts)]
  have hi' : arg.length≤N := (field_len _ _ (List.mem_cons_self ..)).trans hi
  have hc : (tableWord (children ts)).length≤N := (field_len _ _ (by simp : tableWord (children ts)∈[x,tableWord (children ts)])).trans hi'
  have hr : (child p.keyLen T N).M.run arg=d.map ChildPacket.rendered :=
    ChildPacket.run_machine p _ _ _ x ts ht (entry_ok _ _ hc) (Nat.le_add_left ..) (hi'.trans (Nat.le_add_right ..))
  change _=(d.map (fun r => (r.1,xs,r.2))).map job
  rw [PMF.map_comp,← PMF.bind_pure_comp]
  apply map_chain _ _ _ d (fun r => encodeTuple [ChildPacket.rendered r,encodeTuple xs]) (by
    rw [first_run _ _ _ _ hi,hr,PMF.map_comp];rfl)
  · intro r hr hb
    apply pure_chain _ _ _ _ (childJoin_run _ _ _ hb)
    intro hn
    have hh := child_tag p x ts r hr
    change _=PMF.pure (encodeTuple [r.1,encodeTuple xs,[(payload r.2).1],(payload r.2).2])
    rw [hh]
    have he : ChildPacket.rendered r ++ encodeTuple [encodeTuple xs] = encodeTuple [r.1,(payload r.2).2,encodeTuple xs] := by
      simp [ChildPacket.rendered,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    rw [he] at hn ⊢
    exact childJob_run _ _ _ _ hn

theorem read_run (p : PRF.Params) (T N : ℕ) (x a : Word) (xs : List Word) (c : Cell)
    (ht : CellsOK p.inLen p.keyLen T c)
    (hi : (encodeTuple [x,encodeTuple xs,SelectCell.bytes c,a]).length≤N) :
    (readCell p.keyLen T N).M.run (encodeTuple [x,encodeTuple xs,SelectCell.bytes c,a])=
      (jobs p x xs a c).map job := by
  apply pure_chain _ _ _ _ (cellSplit_run _ _ _ _ _ hi)
  intro hn
  let tag := [(payload c).1]
  let data := (payload c).2
  have hc : SelectCell.bytes c=encodeTuple [tag,data] := rfl
  have hb : (encodeTuple [x,encodeTuple xs,tag,data,a]).length≤(cellSplit N).bound := by
    simpa only [hc,encodeTuple_cons,encodeTuple_nil,List.append_nil,List.append_assoc] using hn
  have h := cellBranch_run _ x (encodeTuple xs) tag data a hb
  have he : MultiTapeTM.frame x ++ (MultiTapeTM.frame (encodeTuple xs) ++ (SelectCell.bytes c ++ encodeTuple [a])) =
      encodeTuple [x,encodeTuple xs,tag,data,a] := by simp [hc,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [he]
  apply pure_chain _ _ _ _ h
  intro hh
  rw [PacketBranch.run_stage _ _ _ _ _ _ hh]
  cases c with
  | inl tbl =>
    change (readRandom _ _ _).M.run _=_
    apply random_run p T _ x tbl xs ht.1
    exact (field_len _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans hh
  | inr o =>
    cases o with
    | none =>
      change (idStage _).M.run _=_
      rw [id_run _ _ ((field_len _ _ (List.mem_cons_self ..)).trans hh)]
      simp [jobs,PMF.pure_map,job,tag,data,payload,plantedCell]
    | some key =>
      change (idStage _).M.run _=_
      rw [id_run _ _ ((field_len _ _ (List.mem_cons_self ..)).trans hh)]
      simp [jobs,PMF.pure_map,job,tag,data,payload,keyedCell,encodeTuple_cons]

theorem job_bounds (p : PRF.Params) (ell : ℕ) (x a : Word) (xs : List Word) (c : Cell)
    (ha : a.length=p.keyLen) (hx : x.length=p.inLen) (hl : xs.length+1≤ell)
    (hs : ∀ b∈xs,b.length=p.inLen) (hc : keyOK p.keyLen c)
    (j : Job) (hj : j∈(jobs p x xs a c).support) :
    j.1.length=p.keyLen ∧ j.2.1.length≤ell ∧ ∀ b∈j.2.1,b.length=p.inLen := by
  cases c with
  | inr o =>
    cases o with
    | none => obtain rfl := (PMF.mem_support_pure_iff ..).mp hj;exact ⟨ha,(Nat.le_succ _).trans hl,hs⟩
    | some key => obtain rfl := (PMF.mem_support_pure_iff ..).mp hj;exact ⟨hc,hl,by simpa using And.intro hx hs⟩
  | inl tbl =>
    obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hj
    refine ⟨?_,(Nat.le_succ _).trans hl,hs⟩
    simp only [LazyChildren.read] at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;simp [PRF.funWord]
    · obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;exact BitString.length_of_mem_support_uniformList hy

def compute (F : Word → Word → Word) (j : Job) := (cascade F j.1 j.2.1,j.2.2)

theorem jobs_eq (s k n ell : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (x a : Word) (xs : List Word) (c : Cell) (ha : a.length=k) (hx : x.length=n) (hl : xs.length+1≤ell)
    (hs : ∀ b∈xs,b.length=n) (hk : keyOK k c) :
    (jobs (prfP s k n) x xs a c).map (compute F)=runCell s k n ell f (fun _ => a) x xs c := by
  cases c with
  | inr o =>
    cases o with
    | none => simp [jobs,runCell,PRF.evalOracle,hx,suffix_eq s k n ell f F hc hw a xs ha (by omega) hs,compute]
    | some key =>
      simp [jobs,runCell,suffix_eq s k n ell f F hc hw key (x::xs) hk hl (by simpa using And.intro hx hs),compute]
  | inl tbl =>
    rw [runCell,jobs,PMF.map_comp,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    have hh := job_bounds (prfP s k n) ell x a xs (.inl tbl) ha hx hl hs hk (r.1,xs,r.2)
      ((PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩)
    rw [suffix_eq s k n ell f F hc hw _ _ hh.1 hh.2.1 hh.2.2,PMF.pure_map];rfl

theorem eval_run (s k n ell T N : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (x a : Word) (xs : List Word) (c : Cell) (ha : a.length=k) (hx : x.length=n) (hl : xs.length+1≤ell)
    (hs : ∀ b∈xs,b.length=n) (hk : keyOK k c) (ht : CellsOK n k T c)
    (hi : (encodeTuple [x,encodeTuple xs,SelectCell.bytes c,a]).length≤N) :
    (evalCell s k n ell T f N).M.run (encodeTuple [x,encodeTuple xs,SelectCell.bytes c,a]) =
      (runCell s k n ell f (fun _ => a) x xs c).map answer := by
  rw [← jobs_eq s k n ell f F hc hw x a xs c ha hx hl hs hk,PMF.map_comp,← PMF.bind_pure_comp]
  apply map_chain _ _ _ _ job (read_run (prfP s k n) T N x a xs c ht hi)
  intro j hj hlen
  have hh := job_bounds (prfP s k n) ell x a xs c ha hx hl hs hk j hj
  apply pure_carry _ _ _ _ _ (MultiTapeTM.frame (cascade F j.1 j.2.1)) _ (keyJob_run _ _ _ _ _ hlen)
  · intro _
    exact Forward.run_core s k n ell f F hc hw _ _ hh.1 hh.2.1 hh.2.2
  · intro h
    exact doneCell_run _ _ _ _ h

end Foundations.Cascade.CellExecution
