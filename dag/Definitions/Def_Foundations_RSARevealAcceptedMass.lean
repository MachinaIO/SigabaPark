import Definitions.Def_Foundations_RSARevealSamplerGap
/-! # Exact native and ideal mass of each accepted RSA blinding residue
The two rejection samplers are uniform conditional on acceptance. Their
unnormalized masses differ by their respective finite-retry completion rates. -/
namespace Foundations.RSARevealAcceptedMass
open SigabaNeo Cslib Cslib.Probability.PMF RSATDF RSARevealRange
open RSA (uniformBelow)
open scoped ENNReal
theorem total {α : Type} [DecidableEq α] (c : PMF α) (S : Finset α) (k : ℝ≥0∞)
    (uniform : ∀ a∈S,c a=k) (a : α) (ha : a∈S) (T : ℕ) :
    (S.card:ℝ≥0∞)*tryLoop c S T (some a)+tryLoop c S T none=1 := by
  have first : (∑' x,if x∈S then c x*(PMF.pure (some x):PMF (Option α)) (some a) else 0)=k := by
    rw [tsum_eq_single a]
    · simp [ha,uniform _ ha]
    · intro v hv;by_cases mem : v∈S <;> simp [mem,PMF.pure_apply,hv,Ne.symm hv]
  induction T with
  | zero => simp [tryLoop_zero]
  | succ T ih =>
    have opt : tryLoop c S (T+1) none=rejMass c S*tryLoop c S T none := by simp [tryLoop_none,pow_succ,mul_comm]
    rw [opt,tryLoop_succ,tryStep_apply,first]
    calc _ = (S.card:ℝ≥0∞)*k+rejMass c S*((S.card:ℝ≥0∞)*tryLoop c S T (some a)+tryLoop c S T none) := by ring
         _ = 1 := by rw [ih,mul_one,card_mul_add_rejMass _ _ _ uniform]

theorem realTotal {α : Type} [DecidableEq α] (c : PMF α) (S : Finset α) (k : ℝ≥0∞)
    (uniform : ∀ a∈S,c a=k) (a : α) (ha : a∈S) (T : ℕ) :
    (S.card:ℝ)*(tryLoop c S T (some a)).toReal=1-(tryLoop c S T none).toReal := by
  have h:=congrArg ENNReal.toReal (total c S k uniform a ha T)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _)] at h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at h
  linarith
variable {n : ℕ} [NeZero n]
theorem slots (w e b T : ℕ) (hn : 1<n) (hw : n<2^w) (hb : b<n) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (image e u)) (a : ZMod n) (ha : image e u a∈interval b hb) :
    let native:=((RSARevealRetryMachine.machine w e b T).run (RSABlinderTrial.input w n (u:ZMod n).val)).map RSARevealRetryMachine.decode
    let ideal:=RSARevealTableClock.draw e b T hb u
    (b:ℝ)*(native (some a.val)).toReal=1-(1-(b:ℝ)/(2:ℝ)^w)^T ∧
      (b:ℝ)*(ideal (some a)).toReal=1-(1-(b:ℝ)/n)^T := by
  intro native ideal
  have acc : a.val∈RSARevealFairTape.accepted e b hb u := by
    apply (RSARevealFairTape.legal ..).mpr
    simpa using And.intro a.val_lt ((membership ..).mp ha)
  have f:=realTotal (uniformBelow (2^w)) (RSARevealFairTape.accepted e b hb u) ((2^w:ℕ):ℝ≥0∞)⁻¹
    (fun v hv=>uniformBelow_apply_of_lt (((RSARevealFairTape.legal ..).mp hv).1.trans hw)) _ acc T
  have card : (RSARevealSampling.eligible e u (interval b hb)).card=b := by
    simpa [RSARevealFairTape.accepted] using RSARevealFairTape.cardinal e b hb u perm
  have s:=realTotal (uniformOfFintype (ZMod n)) (RSARevealSampling.eligible e u (interval b hb)) (n:ℝ≥0∞)⁻¹
    (by intro v hv;simp [uniformOfFintype_apply,ZMod.card]) a (by simp [RSARevealSampling.eligible,ha]) T
  have clocks:=RSARevealSamplerGap.clocks w e b T hn hw hb u perm
  have law : native=tryLoop (uniformBelow (2^w)) (RSARevealFairTape.accepted e b hb u) T := by
    rw [show native=_ from RSARevealRetryMachine.run _ _ _ _ _ _ hn hw (u:ZMod n).val_lt hb,RSARevealTrialLaw.law _ _ _ _ hn hw hb u,RSARevealFairTape.law]
  rw [RSARevealFairTape.cardinal _ _ _ _ perm,←law] at f
  rw [card] at s
  exact ⟨f.trans (congrArg (1-·) clocks.2),s.trans (congrArg (1-·) clocks.1)⟩
end Foundations.RSARevealAcceptedMass
