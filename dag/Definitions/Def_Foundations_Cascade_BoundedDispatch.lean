import Definitions.Def_Foundations_Cascade_NodeDispatch
import Definitions.Def_Foundations_Cascade_PrivateState
import Definitions.Def_Foundations_PKE_OneCCAtoCCA

/-! # Running the cascade dispatch within the adversary query budget

Every reachable keyed cell has the exact PRF key width. A capped dispatch
freezes once the history contains as many accepted fresh queries as the
machine's time bound; it has exactly the uncapped reduction output law.
-/
namespace Foundations.Cascade.BoundedDispatch
open SigabaNeo Cslib LazyChildren LazySim NodeDispatch PrivateState NMAC

def validKeys (k : ℕ) (ts : Nodes) := ∀ e∈ts,keyOK k e.2

theorem update_valid (k : ℕ) (u : List Word) (v : Cell) (ts : Nodes)
    (hv : keyOK k v) (h : validKeys k ts) : validKeys k (update u v ts) := by
  induction ts with
  | nil => simpa [update,validKeys] using hv
  | cons e ts ih =>
    obtain ⟨x,c⟩ := e
    change (∀ e∈(x,c)::ts,_) at h
    have ht : validKeys k ts := fun e he => h e (List.mem_cons_of_mem _ he)
    by_cases he : u=x
    · simpa [update,he,validKeys] using And.intro hv ht
    · simpa [update,he,validKeys] using And.intro (h (x,c) (by simp)) (ih ht)

theorem read_valid (p : PRF.Params) (F V) (x : Word) (c : Cell) (hc : keyOK p.keyLen c)
    (z : Word × Cell) (hz : z∈(LazyChildren.read p F V x c).support) : keyOK p.keyLen z.2 := by
  cases c with
  | inr o => cases o <;> obtain rfl := (PMF.mem_support_pure_iff ..).mp hz <;> exact hc
  | inl t =>
    simp only [LazyChildren.read] at hz
    split at hz
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;trivial
    · obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;trivial

theorem preserve (s k n level pos : ℕ) (F V) (xs : List Word) (ts : Nodes)
    (h : validKeys k ts) (z : Word × Nodes)
    (hz : z∈(LazySim.inner (prfP s k n) F V level pos xs ts).support) : validKeys k z.2 := by
  unfold LazySim.inner at hz
  split at hz
  · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact h
  · rw [dispatch_walk] at hz
    obtain ⟨v,hv,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨r,hr,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact update_valid k _ _ ts (read_valid _ _ _ _ _ (choose_ok s k n pos 0 _ _ h _ hv) _ hr) h

abbrev State := PfTab × Nodes

noncomputable def capped (N : ℕ) (O : Q → StateT State PMF Word) (q : Q) (st : State) :=
  if st.1.length<N then O q st else PMF.pure ([],st)

theorem cap_law (p : PrefixFreePRF.Params) (g : List Word → Nodes → PMF (Word × Nodes))
    (A : Machine 1) (pw : Word) :
    A.runWith (capped A.time (pfW p g)) pw ([],[]) = A.runWith (pfW p g) pw ([],[]) := by
  symm
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time pw).1
  apply PKE.runWith_congr_budget (pfW p g) _ (fun st => st.1.length) A.time _ _
    (hb.of_le (fun _ => le_rfl)) ([],[]) (by simp)
  · intro q st hs;simp [capped,hs]
  · intro q st y hy
    rcases pfW_support p g q st y hy with h|⟨xs,_,_,z,_,rfl⟩ <;> simp_all

noncomputable def oracle (s k n ell s' t1 t2 N : ℕ) (f : Impl PRF.sig) (V : Word → Word) :=
  PrivateState.handler (indices ell t1 t2) ([],[]) (fun i =>
    capped N (pfW (cp (prfP s k n) ell s') (dispatch s k n ell i.1 i.2 f V)))

theorem output (s k n ell s' t1 t2 : ℕ) (f : Impl PRF.sig) (F V)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (hV : ∀ x : Word,x.length=n → (V x).length=k) (A : Machine 1) :
    (A.runWith (oracle s k n ell s' t1 t2 A.time f V) (PrefixFreePRF.paramsWord (cp (prfP s k n) ell s')) none).map Prod.fst =
      redLaw (prfP s k n) ell s' F t1 t2 A V := by
  rw [← PrivateState.reduction_output (prfP s k n) ell s' t1 t2 F V A,
    oracle,PrivateState.oracle,saved_output,saved_output]
  congr 1
  funext i
  rw [cap_law]
  symm
  apply pfW_rep (cp (prfP s k n) ell s') _ _ (fun _ ts => ts) (fun st => validKeys k st.2)
    (fun _ ts xs hs _ _ z hz => preserve s k n i.1 i.2 F V xs ts hs z hz)
  · intro st ts xs hs hacc _
    rw [dispatch_eq s k n ell i.1 i.2 f F V hc hw hV xs ts hs hacc.2.1.1 hacc.2.1.2]
    exact PMF.map_id _
  · simp [validKeys]

end Foundations.Cascade.BoundedDispatch
