import Definitions.Def_Foundations_RSARevealRetryMachine
import Definitions.Def_Foundations_RSAFDHIntervalLoss
/-! # Transfer from ideal interval blinders to fixed-width fair-bit trials
The ideal accepted-coordinate law is dominated by the actual native retry
machine with additive defect equal to its timeout probability. This direction
bounds the success lost by implementing an arbitrary continuation. -/
namespace Foundations.RSAFDHIntervalDomination
open Classical SigabaNeo Cslib NumberKit RSA RSATDF RSARevealFairTape RSARevealRange
open scoped ENNReal
private theorem opt {α : Type} (f : Option α → ℝ≥0∞) : ∑' o,f o=f none+∑' a,f (some a) := by
  rw [←(Equiv.optionEquivSumPUnit.{0,0} α).symm.tsum_eq,ENNReal.summable.tsum_sum ENNReal.summable]
  simp [add_comm]

theorem reverse {α : Type} (μ : PMF (Option α)) (ν : PMF α)
    (sub : ∀ a, μ (some a)≤ν a) :
    Dominated (ν.map some) μ 1 ((μ none).toReal) := by
  classical
  let d : Option α → ℝ≥0∞ := fun o => o.elim 0 (fun a => ν a-μ (some a))
  have point (a : α) : (ν.map some) (some a)=ν a := by
    rw [PMF.map_apply,tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]
    simp
  refine ⟨d,?_,?_⟩
  · intro o
    cases o with
    | none => simp [PMF.map_apply]
    | some a => rw [point,ENNReal.ofReal_one,one_mul];simpa [d,add_tsub_cancel_of_le (sub a)]
  · rw [ENNReal.ofReal_toReal (μ.apply_ne_top _)]
    have sums : ∑' a,(μ (some a)+d (some a))=1 := by
      simpa only [d,Option.elim_some,add_tsub_cancel_of_le (sub _)] using ν.tsum_coe
    rw [ENNReal.tsum_add] at sums
    have total := μ.tsum_coe
    rw [opt] at total
    rw [opt,show d none=0 from rfl,zero_add]
    have fin : (∑' a,μ (some a))≠⊤ := by intro htop;simp [htop] at total
    apply le_of_eq
    apply (ENNReal.add_left_inj fin).mp
    exact (add_comm _ _).trans (sums.trans total.symm)
theorem tries {α : Type} [DecidableEq α] (cand : PMF α) (S : Finset α) (hs : S.Nonempty)
    (κ : ℝ≥0∞) (flat : ∀ a∈S,cand a=κ) (T : ℕ) :
    Dominated ((Probability.PMF.uniformOfFinset S hs).map some) (tryLoop cand S T) 1
      ((tryLoop cand S T none).toReal) := by
  apply reverse
  intro a
  rw [Probability.PMF.uniformOfFinset_apply]
  have le := tryLoop_some_le cand S κ flat T a
  by_cases mem : a∈S <;> simpa [mem] using le
theorem existsBlinder {n : ℕ} [NeZero n] (l e : ℕ) (hb : bound l<n)
    (u : (ZMod n)ˣ) (perm : Function.Bijective (image e u)) :
    (accepted e (bound l) hb u).Nonempty := by
  apply Finset.card_pos.mp
  rw [cardinal _ _ _ _ perm];unfold bound;positivity

theorem physical {n : ℕ} [NeZero n] (l e T : ℕ) (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l))
    (hb : bound l<n) (interval : n≤4*bound l) (u : (ZMod n)ˣ) (perm : Function.Bijective (image e u)) :
    let S := accepted e (bound l) hb u
    let ok : S.Nonempty := existsBlinder l e hb u perm
    Dominated ((Probability.PMF.uniformOfFinset S ok).map some)
      (((RSARevealRetryMachine.machine (2*l) e (bound l) T).run
        (RSABlinderTrial.input (2*l) n (u:ZMod n).val)).map RSARevealRetryMachine.decode) 1 ((3/4:ℝ)^T) := by
  intro S ok
  rw [RSARevealRetryMachine.run _ _ _ _ _ _ hn hw (u:ZMod n).val_lt hb,
    RSARevealTrialLaw.law _ _ _ _ hn hw hb u,←RSARevealFairTape.rsaClock l e T hl hb interval u perm,RSARevealFairTape.law]
  apply tries _ _ ok ((2^(2*l):ℕ):ℝ≥0∞)⁻¹
  intro a ha
  exact uniformBelow_apply_of_lt (((legal _ _ _ _ _).mp ha).1.trans hw)
end Foundations.RSAFDHIntervalDomination
