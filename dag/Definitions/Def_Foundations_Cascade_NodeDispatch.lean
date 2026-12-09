import Definitions.Def_Foundations_Cascade_CacheWrite
import Definitions.Def_Foundations_NMAC_ForwardRequest

/-! # Selecting the cascade call and recording its node

A keyed node runs the compression machine on the current block and the
remaining blocks. A planted node forwards just the current block and uses
the returned key for the suffix. A random node reuses or extends its finite
child cache. The same insertion-ordered tape update serves all three cases.
-/
namespace Foundations.Cascade.NodeDispatch
open SigabaNeo Cslib LazyChildren LazySim LazyWalk CacheWrite CacheLookup RedLookup NMAC Turing

def update (u : List Word) (v : Cell) : Nodes → Nodes
  | [] => [(u,v)]
  | (k,w)::ts => if u=k then (k,v)::ts else (k,w)::update u v ts

def encoded (ts : Nodes) := tagged (nodes ts)
def record (u : List Word) (v : Cell) : Entry := (encodeTuple u,payload v)

theorem put_encoded (u : List Word) (v : Cell) (ts : Nodes) :
    put (record u v) (encoded ts) = encoded (update u v ts) := by
  induction ts with
  | nil => rfl
  | cons e ts ih =>
    obtain ⟨k,w⟩ := e
    by_cases h : u=k
    · subst k; simp [put,encoded,tagged,nodes,record,update]
    · simpa [put,encoded,tagged,nodes,record,update,h,Ne.symm h,encodeTuple_injective.eq_iff]
        using ih

noncomputable def chooseCell (mk : ℕ → PMF Cell) (u : List Word) (j : ℕ) (ts : Nodes) :=
  match lookN ts u with
  | some v => PMF.pure v
  | none => mk (j+ts.length)

theorem dispatch_walk {Y α : Type} (mk : ℕ → PMF Cell) (rd : Cell → PMF (Y × Cell))
    (u : List Word) (j : ℕ) (ts : Nodes) (g : Y → Nodes → PMF α) :
    walk mk rd u j ts g = (chooseCell mk u j ts).bind (fun v =>
      (rd v).bind fun z => g z.1 (update u z.2 ts)) := by
  induction ts generalizing j g with
  | nil => simp [walk,chooseCell,lookN,update]
  | cons e ts ih =>
    obtain ⟨k,v⟩ := e
    by_cases h : u=k
    · subst k; simp [walk,chooseCell,lookN,update,List.find?]
    · have hl : lookN ((k,v)::ts) u=lookN ts u := by simp [lookN,List.find?,Ne.symm h]
      simp only [walk,h,ite_false,ih,chooseCell,hl,update,List.length_cons]
      rw [show j+1+ts.length=j+(ts.length+1) by omega]

theorem run_write_node (B L t N : ℕ) (u : List Word) (v : Cell) (ts : Nodes)
    (ht : ts.length ≤ t) (hl : (tableWord (encoded ts)).length ≤ L)
    (hv : GGMHM.EntOK B (record u v)) (he : ∀ e∈encoded ts,GGMHM.EntOK B e)
    (hi : (encodeTuple [encodeTuple u,GGM.encE (record u v),tableWord (encoded ts)]).length ≤ N) :
    (CacheWrite.machine B L t N).run
        (encodeTuple [encodeTuple u,GGM.encE (record u v),tableWord (encoded ts)]) =
      PMF.pure (tableWord (encoded (update u v ts))) := by
  rw [← put_encoded,← CacheWrite.run_machine B L t N _ _ (by simpa [encoded,tagged,nodes] using ht)
    hl hv he hi]
  rfl

/-- The actual output of one bounded cascade call, decoded from its single frame. -/
noncomputable def suffix (s k n ell : ℕ) (f : Impl PRF.sig) (a : Word) (xs : List Word) :=
  ((Forward.core s k n ell f).run (encodeTuple [[],a,encodeTuple xs])).map StreamCipher.dec1

theorem suffix_eq (s k n ell : ℕ) (f : Impl PRF.sig) (F) (hc : Computes (prfP s k n) f F)
    (hw : PRF.WellFormed (prfP s k n) f) (a : Word) (xs : List Word)
    (ha : a.length=k) (hl : xs.length≤ell) (hx : ∀ x∈xs,x.length=n) :
    suffix s k n ell f a xs = PMF.pure (cascade F a xs) := by
  rw [suffix,Forward.run_core _ _ _ _ _ _ hc hw a xs ha hl hx,PMF.pure_map]
  rw [← SigabaNeo.Tape.Prog.encodeTuple_single,PRFMAC.dec1_encodeTuple_single]

noncomputable def runCell (s k n ell : ℕ) (f : Impl PRF.sig) (V : Word → Word)
    (x : Word) (xs : List Word) : Cell → PMF (Word × Cell)
  | .inr (some a) => (suffix s k n ell f a (x::xs)).map (·,keyedCell a)
  | .inr none => (PRF.evalOracle n (fun u => PMF.pure (V u)) (0,x) ()).bind fun z =>
      (suffix s k n ell f z.1 xs).map (·,plantedCell)
  | .inl T =>
    (LazyChildren.read (prfP s k n) (fun _ _ => []) (fun _ => []) x (.inl T)).bind fun z =>
      (suffix s k n ell f z.1 xs).map (·,z.2)

def keyOK (k : ℕ) : Cell → Prop
  | .inr (some a) => a.length=k
  | _ => True

theorem runCell_eq (s k n ell : ℕ) (f : Impl PRF.sig) (F V) (hc : Computes (prfP s k n) f F)
    (hw : PRF.WellFormed (prfP s k n) f) (hV : ∀ x : Word,x.length=n → (V x).length=k)
    (x : Word) (xs : List Word) (hx : x.length=n) (hl : xs.length+1≤ell)
    (hs : ∀ a∈xs,a.length=n) (c : Cell) (hk : keyOK k c) :
    runCell s k n ell f V x xs c =
      (LazyChildren.read (prfP s k n) F V x c).map (fun z => (cascade F z.1 xs,z.2)) := by
  cases c with
  | inr o =>
    cases o with
    | some a =>
      rw [runCell,suffix_eq _ _ _ _ _ _ hc hw a (x::xs) hk hl (by simpa only [List.forall_mem_cons] using And.intro hx hs),
        PMF.pure_map]
      simp [LazyChildren.read,PMF.pure_map,cascade_cons]
    | none =>
      simp [runCell,PRF.evalOracle,hx,PMF.pure_map,LazyChildren.read,
        suffix_eq s k n ell f F hc hw (V x) xs (hV x hx) (by omega) hs]
  | inl T =>
    simp only [runCell,LazyChildren.read]
    cases ht : GGM.look T x with
    | some y =>
      simp only [PMF.pure_bind,PMF.pure_map]
      rw [suffix_eq _ _ _ _ _ _ hc hw _ xs (by simp [PRF.funWord,prfP]) (by omega) hs,PMF.pure_map]
    | none =>
      rw [PMF.bind_map,PMF.map_comp,← PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      intro y hy
      simp only [Function.comp_apply]
      rw [suffix_eq _ _ _ _ _ _ hc hw y xs (BitString.length_of_mem_support_uniformList hy)
        (by omega) hs,PMF.pure_map]

theorem choose_ok (s k n pos j : ℕ) (u : List Word) (ts : Nodes)
    (h : ∀ e∈ts,keyOK k e.2) :
    ∀ v∈(chooseCell (fresh (prfP s k n) pos) u j ts).support,keyOK k v := by
  intro v hv
  unfold chooseCell at hv
  split at hv
  · rename_i a ha
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
    unfold lookN at ha
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact h e (List.mem_of_find?_eq_some he)
  · unfold fresh at hv
    split at hv
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hv; trivial
    · split at hv
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp hv; trivial
      · obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
        exact BitString.length_of_mem_support_uniformList ha

noncomputable def dispatch (s k n ell level pos : ℕ) (f : Impl PRF.sig) (V : Word → Word)
    (xs : List Word) (ts : Nodes) : PMF (Word × Nodes) :=
  if xs.length < level+1 then (uniformWord k).map (·,ts)
  else (chooseCell (fresh (prfP s k n) pos) (xs.take level) 0 ts).bind fun c =>
    (runCell s k n ell f V (xs.getD level []) (xs.drop (level+1)) c).map fun z =>
      (z.1,update (xs.take level) z.2 ts)

theorem dispatch_eq (s k n ell level pos : ℕ) (f : Impl PRF.sig) (F V) (hc : Computes (prfP s k n) f F)
    (hw : PRF.WellFormed (prfP s k n) f) (hV : ∀ x : Word,x.length=n → (V x).length=k)
    (xs : List Word) (ts : Nodes) (hk : ∀ e∈ts,keyOK k e.2) (hl : xs.length≤ell)
    (hs : ∀ x∈xs,x.length=n) :
    dispatch s k n ell level pos f V xs ts = LazySim.inner (prfP s k n) F V level pos xs ts := by
  by_cases h : xs.length < level+1
  · simp [dispatch,LazySim.inner,h,prfP]
  simp only [dispatch,LazySim.inner,h,ite_false,dispatch_walk]
  apply Probability.PMF.bind_congr_on_support
  intro c hv
  have hi : level < xs.length := by omega
  have hx : (xs.getD level []).length=n := by
    rw [List.getD_eq_getElem _ _ hi];exact hs _ (List.getElem_mem hi)
  rw [runCell_eq s k n ell f F V hc hw hV _ _ hx (by rw [List.length_drop];omega)
    (fun a ha => hs a (List.mem_of_mem_drop ha)) c (choose_ok s k n pos 0 _ ts hk c hv),PMF.map_comp]
  rfl

end Foundations.Cascade.NodeDispatch
