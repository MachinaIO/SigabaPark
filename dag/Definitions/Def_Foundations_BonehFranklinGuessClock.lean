import Definitions.Def_Foundations_BonehFranklinGuessing

/-! # The guess budget from the native adversary clock
Each adversarial port call can insert at most one shared ROM entry, even
when the lookup is private to the scheme. A legal challenge inserts or hits
the selected target. Later calls preserve this membership.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace Foundations.BonehFranklin.GuessClock
open SigabaNeo Cslib ROM

def tracked (b : Bool) (s : IBE.GameState × ROM.State) :=
  ∀ i, s.1.targets[if b then 1 else 0]?=some i → i∈s.2.table.map Prod.fst

private theorem present {i h : Word} (l : Table) (hit : l.lookup i=some h) : i∈l.map Prod.fst := by
  induction l with
  | nil => simp at hit
  | cons p l ih =>
    obtain ⟨j,w⟩ := p
    by_cases e : i=j
    · simp [e]
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,show (i==j)=false from beq_eq_false_iff_ne.mpr e] using hit))

theorem hash_info (g : P) (p : IBE.Params) (pub : Bool) (i : Word) (s : ROM.State)
    (r : Word × ROM.State) (hr : r∈(hashPoint g p pub i s).support) :
    r.2.table.length≤s.table.length+1 ∧ s.table.map Prod.fst ⊆ r.2.table.map Prod.fst ∧
      (IBE.IsId p i → i∈r.2.table.map Prod.fst) := by
  by_cases hi : IBE.IsId p i
  · cases hit : s.table.lookup i with
    | some w =>
      obtain rfl : r=(w,ROM.record pub s i) := by
        cases pub <;> simpa [hashPoint,hi,memoize_of_some _ _ _ _ hit,ROM.record] using hr
      cases pub <;> simp [ROM.record,present s.table hit]
    | none =>
      simp only [hashPoint,hi,ite_true,memoize_of_none _ _ _ hit,PMF.map_comp,PMF.mem_support_map_iff] at hr
      obtain ⟨v,hv,rfl⟩ := hr
      simp only [Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.mem_support_bind_iff,PMF.mem_support_pure_iff] at hv
      obtain ⟨_,_,rfl⟩ := hv
      cases pub <;> simp [ROM.record]
  · obtain rfl : r=([],ROM.record pub s i) := by simpa [hashPoint,hi] using hr
    cases pub <;> simp [ROM.record,hi]

theorem step (g : P) (p : IBE.Params) (C : Components) (b : Bool) (u a q s r)
    (hr : r ∈ (challenger g p C b u a q s).support) :
    r.2.2.table.length≤s.2.table.length+1 ∧ (tracked b s → tracked b r.2) := by
  rw [←Adaptive.public_reply] at hr
  have still (st : IBE.GameState × ROM.State) (w : Word) (h : r∈(PMF.pure (w,st)).support)
      (eq : st=s) : r.2.2.table.length≤s.2.table.length+1 ∧ (tracked b s → tracked b r.2) := by
    obtain rfl := (PMF.mem_support_pure_iff ..).mp h
    subst st;simp
  have ask (pub : Bool) (i : Word) (next : IBE.GameState) (f : Word → PMF Word)
      (good : tracked b s → ∀ j, next.targets[if b then 1 else 0]?=some j →
        j∈s.2.table.map Prod.fst ∨ (j=i ∧ IBE.IsId p i))
      (h : r∈((hashPoint g p pub i s.2).bind fun v => (f v.1).map fun w => (w,next,v.2)).support) :
      r.2.2.table.length≤s.2.table.length+1 ∧ (tracked b s → tracked b r.2) := by
    obtain ⟨v,hv,hr⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    obtain ⟨len,old,new⟩ := hash_info g p pub i s.2 v hv
    refine ⟨len,fun tr j hj => ?_⟩
    rcases good tr j hj with h|⟨rfl,h⟩
    · exact old h
    · exact new h
  unfold Adaptive.reply at hr
  split at hr
  · exact ask _ _ _ _ (fun tr j hj => Or.inl (tr j hj)) hr
  split at hr
  · split at hr
    · exact ask false q.2 {s.1 with keyed:=s.1.keyed++[q.2]} (fun h => PMF.pure (g.curve.encPoint (g.curve.smul a (readPoint g h)))) (fun tr j hj => Or.inl (tr j hj)) hr
    · exact still _ _ hr rfl
  split at hr
  · rename_i i m j n parse
    split at hr
    · rename_i ok
      dsimp only at hr
      let body (h : Word) : PMF Word := do
        let v ← Pairing.scalar g
        let x := g.smul2 v g.gen2
        let z := g.pair (readPoint g h) (g.smul2 v u)
        let k ← KDF.eval C.kdfParams C.kdf (g.encTwist x) (g.encGT z)
        let c ← Cipher.enc C.cipherParams C.cipher k (if b then n else m)
        return encodeTuple [g.encTwist x,c]
      apply ask false (if b then j else i) {s.1 with challenged:=true,targets:=[i,j]} body _ hr
      intro _ z hz
      right
      cases b <;> simp_all
    · exact still _ _ hr rfl
  · exact still _ _ hr rfl

theorem supported (g : P) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (t : Guessing.Trace) (ht : t∈(privacyExp g p C b A).support) :
    (Guessing.history t).length≤A.time ∧ tracked b t.2 := by
  obtain ⟨k,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp ht
  let input := encodeTuple [IBE.paramsWord p,g.encTwist k.1]
  have bound := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  constructor
  · simp only [Guessing.history,List.length_reverse,List.length_map]
    rw [← Nat.zero_add A.time]
    apply OracleComp.IsCostBounded.measure_le bound _ (fun s : IBE.GameState × ROM.State => s.2.table.length) _ hr
    intro q s w st h
    cases q with
    | inl j =>
      change (w,st)∈(StateT.lift (ProbComp.unifOracle j) s).support at h
      simp only [StateT.lift,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff,PMF.mem_support_pure_iff,Prod.mk.injEq] at h
      obtain ⟨_,_,_,rfl⟩ := h;simp
    | inr q => exact (step g p C b k.1 k.2 q s (w,st) h).1
  · exact ProbOracleComp.runWith_invariant _ (tracked b)
      (fun q s tr w st h => (step g p C b k.1 k.2 q s (w,st) h).2 tr)
      (A.machine.runOracle A.time input) ({},empty) (by cases b <;> simp [tracked])
      t.1 t.2 hr

theorem guessing (g : P) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (t : Guessing.Trace) (i : Word) (h : Guessing.selected b t=some i) :
    Guessing.game A.time b (privacyExp g p C b A) (some t) =
      privacyExp g p C b A t * ((A.time+1 : ℕ) : ENNReal)⁻¹ := by
  by_cases ht : t ∈ (privacyExp g p C b A).support
  · obtain ⟨cap,tr⟩ := supported g p C b A t ht
    obtain ⟨j,hj,_⟩ := Guessing.eligible A.time b t i h (by simpa [Guessing.history] using tr i h) (by omega)
    rw [Guessing.point_mass,hj];rfl
  · rw [Guessing.point_mass,(PMF.apply_eq_zero_iff ..).mpr ht]
    split <;> simp

/-- Probability of any event contained in the challenge-bearing traces,
including events depending on both the final word and both ROM logs. -/
theorem event (g : P) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (E : Guessing.Trace → Prop) (legal : ∀ t, E t → ∃ i, Guessing.selected b t=some i) :
    prob (Guessing.game A.time b (privacyExp g p C b A)) (fun o => ∃ t, o=some t ∧ E t) =
      prob (privacyExp g p C b A) E / (A.time+1 : ℕ) := by
  classical
  let D := privacyExp g p C b A
  let G := Guessing.game A.time b D
  have e : G.toOuterMeasure {o | ∃ t, o=some t ∧ E t} =
      D.toOuterMeasure {t | E t} * ((A.time+1 : ℕ) : ENNReal)⁻¹ := by
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,
      ←(Equiv.optionEquivSumPUnit.{0,0} Guessing.Trace).symm.tsum_eq,ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr,
      Set.indicator,Set.mem_setOf_eq,Option.some.injEq,Option.noConfusion,exists_eq_left',
      reduceCtorEq,false_and,exists_false,ite_false,tsum_zero,add_zero]
    rw [←ENNReal.tsum_mul_right]
    apply tsum_congr;intro t
    by_cases good : E t
    · obtain ⟨i,h⟩ := legal t good
      simpa [G,D,good] using guessing g p C b A t i h
    · simp [good]
  simpa only [D,G,prob,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv] using congrArg ENNReal.toReal e

end Foundations.BonehFranklin.GuessClock
