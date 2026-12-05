import Definitions.Def_Foundations_SigmaParsedWitness
import Definitions.Def_Foundations_SigmaBookReplayFiber

/-! The selected-session charge uses the actual probability of a valid
extracted witness, with every later verifier and prover choice still random. -/
namespace Foundations.SigmaParsedWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaSchedule
open SigmaBookRetryMass (Chal Continue)
open SigmaBookSnapshot (Q Log)
noncomputable def rate {R : Relation} (p : Params) (V : Interface) (u : Context R)
    (q : Q) (s : Log) (k : Continue) (e : Chal p.chalLen) :=
  (((SigmaBookRetryMass.run p.chalLen q s k e).map fun z => eligible p V u (List.ofFn e) z.1) true).toReal
theorem mass {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
    (u : Context R) (q : Q) (s : Log) (k : Continue) (old : Chal p.chalLen)
    (ht : u.t.length=V.commit) (hz : u.z.length=V.response) (ok : Accepting p V.impl u.y u.t (List.ofFn old) u.z) :
    (((replay p V u q s k old).map (valid (R:=R) u.y)) true).toReal=avg fun e =>
      if e=old then 0 else rate p V u q s k e := by
  rw [comparison p V br sound u q s k old ht hz ok,Probability.PMF.toReal_uniformOfFintype_bind_apply]
  apply avg_congr
  intro e
  by_cases same : e=old
  · subst e
    simp [PMF.map_const,Function.const_def]
    exact (congrArg ENNReal.toReal (PMF.pure_apply_of_ne false true (by decide))).trans ENNReal.toReal_zero
  · simp [same,Ne.symm same,rate]
theorem charge {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
    (u : Context R) (q : Q) (s : Log) (k : Continue) (old : Chal p.chalLen) (K : ℕ) (bound : K≤2^p.chalLen)
    (ht : u.t.length=V.commit) (hz : u.z.length=V.response) (ok : Accepting p V.impl u.y u.t (List.ofFn old) u.z) :
    let g := avg (rate p V u q s k)
    let price := SigmaSessionCoupling.price K (2^p.chalLen) g
    g*price≤2 ∧ ((K:ℝ)≤price ∨ 1≤(((replay p V u q s k old).map (valid (R:=R) u.y)) true).toReal*price) := by
  intro g price
  apply (SigmaSessionCoupling.prices K _ bound (by positivity) g _ ?_ ?_).2
  · exact Finset.expect_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  · rw [mass p V br sound u q s k old ht hz ok]
    let f := rate p V u q s k
    have point (c : Chal p.chalLen) : f c ≤ (if c=old then 0 else f c)+(if c=old then 1 else 0) := by
      by_cases eq : c=old
      · simp only [eq,ite_true,zero_add]
        apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
        simpa using PMF.coe_le_one ((SigmaBookRetryMass.run p.chalLen q s k old).map fun z => eligible p V u (List.ofFn old) z.1) true
      · simp [eq]
    have H := Finset.expect_le_expect (s:=Finset.univ) (fun c _ => point c)
    rw [Finset.expect_add_distrib] at H
    have single := avg_mem ({old}:Finset (Chal p.chalLen)) (1:ℝ)
    simp only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one,mul_one] at single
    have card : Fintype.card (Chal p.chalLen)=2^p.chalLen := by simp [Chal]
    change g≤avg _ + avg _ at H
    rw [single,card,Nat.cast_pow,Nat.cast_ofNat] at H
    dsimp only [f] at H
    push_cast
    linarith
end Foundations.SigmaParsedWitness
