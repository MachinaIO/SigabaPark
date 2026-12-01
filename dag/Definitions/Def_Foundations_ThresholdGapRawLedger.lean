import Definitions.Def_Foundations_ThresholdGapRawDispatch

/-! Shadowing the reserved associated-data ledger by the raw multi-challenge
ledger. Public encryptions on other tags, repeated encryptions on the pivot
tag, and malformed vectors are included. -/
namespace Foundations.ThresholdGapRawLedger
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapPivot ThresholdGapRawServer ThresholdGapRawDispatch
open GenericThresholdDecC (base)
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

def permitted (s : State) : Action p.n → Prop
  | some (.inr (i,_,d)) => index p.n i∉s.corrupt ∧ allowed s p.t d (index p.n i)
  | _ => True

theorem parsed (z : Query) (s : State) : permitted p s (decode p z s) := by
  classical
  unfold decode
  split
  · trivial
  split
  · split <;> try trivial
    split <;> trivial
  split <;> try trivial
  split
  · rename_i h
    have h1 := Finset.mem_Icc.mp h.2.1.2.1
    change _-1+1 ∉ s.corrupt ∧ allowed s p.t _ (_-1+1)
    simpa only [Nat.sub_add_cancel h1.1] using And.intro h.2.1.2.2 h.2.2
  · trivial

def Represents (L U : Finset (Fin p.n)) (tag : Word) (s : State) :=
  L.map (index p.n)=s.corrupt ∧ tag∈s.challenged ∧ U.map (index p.n)⊆s.corrupt∪s.used tag

noncomputable def debit (L U : Finset (Fin p.n)) (tag : Word) : Action p.n → Finset (Fin p.n)
  | some (.inr (i,c,d)) => if GenericThresholdDecC.VectorGuard.check p.n (PKE.cost (base b E)) c then
      ThresholdGapRoster.ledger p.t L tag (i,c,d) U else U
  | _ => U

private theorem honestIdx (i : Fin p.n) (L : Finset (Fin p.n)) (s : State)
    (eq : L.map (index p.n)=s.corrupt) (hi : index p.n i∉s.corrupt) : i∉L := by
  intro h
  exact hi (eq ▸ Finset.mem_map_of_mem _ h)

theorem eligible (L U : Finset (Fin p.n)) (tag : Word) (s : State) (i : Fin p.n) (c d : Word)
    (rep : Represents p L U tag s) (ok : permitted p s (some (.inr (i,c,d)))) :
    ThresholdGapRoster.legal p.t L tag (i,c,d) U := by
  refine ⟨honestIdx p i L s rep.1 ok.1,?_⟩
  by_cases ht : d=tag
  · subst d;exact Or.inr (budget p U s tag i rep.2.2 rep.2.1 ok.2).1
  · exact Or.inl ht

theorem preserved (L U : Finset (Fin p.n)) (tag : Word) (s : State) (a : Action p.n)
    (rep : Represents p L U tag s) (ok : permitted p s a) :
    Represents p L (debit p b E L U tag a) tag (advance p s a) := by
  rcases a with _|⟨m,n,d⟩|⟨i,c,d⟩
  · exact rep
  · exact ⟨rep.1,Finset.mem_insert_of_mem rep.2.1,rep.2.2⟩
  · have good := eligible p L U tag s i c d rep ok
    by_cases same : d=tag
    · subst d
      have h := budget p U s tag i rep.2.2 rep.2.1 ok.2
      have bound := h.2
      have old : U.map (index p.n) ⊆ (next s tag (index p.n i)).corrupt ∪ (next s tag (index p.n i)).used tag :=
        (Finset.map_subset_map.mpr (Finset.subset_insert _ _)).trans bound
      have corr : (next s tag (index p.n i)).corrupt=s.corrupt := by simp [next,rep.2.1]
      have hit : tag∈(next s tag (index p.n i)).challenged := by simp [next,rep.2.1]
      refine ⟨rep.1.trans corr.symm,hit,?_⟩
      by_cases pass : GenericThresholdDecC.VectorGuard.check p.n (PKE.cost (base b E)) c=true
      · simpa [advance,debit,pass,ThresholdGapRoster.ledger,good.1,h.1] using bound
      · simpa [advance,debit,pass] using old
    · have un : (next s d (index p.n i)).used tag=s.used tag := by
        unfold next;split <;> simp [Function.update_of_ne (Ne.symm same)]
      have corr : (next s d (index p.n i)).corrupt=s.corrupt := by unfold next;split <;> rfl
      have hit : (next s d (index p.n i)).challenged=s.challenged := by unfold next;split <;> rfl
      simpa [Represents,debit,ThresholdGapRoster.ledger,same,advance,corr,hit,un] using rep

noncomputable def plain (ks : List Key) := fun z (_ : Unit) =>
  (ThresholdGapPKEPort.actual b E (ThresholdGapPKEKeys.sec p ks) z).map (fun w => (w,()))

theorem port (ks : List Key) (L U : Finset (Fin p.n)) (tag pk : Word) (s : State) (bit : Bool) (a : Action p.n)
    (rep : Represents p L U tag s) (ok : permitted p s a) :
    ProbOracleComp.runWith (ThresholdGapRoster.oracle p.t L tag [] (ThresholdGapPKEPort.actual b E (ThresholdGapPKEKeys.sec p ks)))
      (serve p b S E pk bit a) U =
      (ProbOracleComp.runWith (plain p b E ks) (serve p b S E pk bit a) ()).map (fun w => (w.1,debit p b E L U tag a)) := by
  rcases a with _|⟨m,n,d⟩|⟨i,c,d⟩
  · simp [serve,debit]
  · simp [serve,debit,ProbOracleComp.runWith_sample,PMF.map_comp,Function.comp_def]
  · have h := eligible p L U tag s i c d rep ok
    by_cases pass : GenericThresholdDecC.VectorGuard.check p.n (PKE.cost (base b E)) c=true
    · simp [serve,debit,component,pass,ThresholdGapRoster.oracle,ThresholdGapRoster.legal,h.1,h.2,plain,
        ProbOracleComp.runWith_query,PMF.map_comp,Function.comp_def,ThresholdGapRoster.ledger]
    · simp [serve,debit,component,pass]

end Foundations.ThresholdGapRawLedger
