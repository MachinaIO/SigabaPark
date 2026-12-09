import Definitions.Def_Foundations_RSARevealAllResidues
import Definitions.Def_Foundations_RSARevealFixedMask
/-! # The finite-retry RSA strategy and tape sampler have different laws
The strategy samples a uniform residue. A finite tape machine samples a
fixed-width word and rejects out-of-modulus candidates. The difference is
visible even on an admissible public unit and one genuine blinding trial. -/
namespace Foundations.RSARevealSamplerGap
open SigabaNeo Cslib RSARevealRange RSATDF
variable {n : ℕ} [NeZero n]
theorem semantic (e b T : ℕ) (hb : b<n) (u : (ZMod n)ˣ) (perm : Function.Bijective (image e u)) :
    (RSARevealTableClock.draw e b T hb u none).toReal=(1-(b:ℝ)/n)^T := by
  have h:=congrArg (fun μ : PMF (Option (ZMod n))=>μ none) (RSARevealSampling.sample_law e u (interval b hb) T)
  rw [PMF.map_apply,tsum_eq_single none] at h
  · simp only [Option.map_none,ite_true] at h
    exact (congrArg ENNReal.toReal h).trans (failure e b T u perm hb)
  · rintro (_|x) h <;> simp_all

theorem clocks (w e b T : ℕ) (hn : 1<n) (hw : n<2^w) (hb : b<n) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (image e u)) :
    (RSARevealTableClock.draw e b T hb u none).toReal=(1-(b:ℝ)/n)^T ∧
    ((((RSARevealRetryMachine.machine w e b T).run (RSABlinderTrial.input w n (u:ZMod n).val)).map
      RSARevealRetryMachine.decode) none).toReal=(1-(b:ℝ)/(2:ℝ)^w)^T := by
  refine ⟨semantic e b T hb u perm,?_⟩
  rw [RSARevealRetryMachine.run _ _ _ _ _ _ hn hw (u:ZMod n).val_lt hb,RSARevealTrialLaw.law _ _ _ _ hn hw hb u,
    RSARevealFairTape.timeout _ _ _ _ hb hw.le u perm]

theorem mismatch :
    (RSARevealTableClock.draw 5 16 1 (by decide : 16<35) (1 : (ZMod 35)ˣ) none).toReal=19/35 ∧
    ((((RSARevealRetryMachine.machine 6 5 16 1).run (RSABlinderTrial.input 6 35 1)).map
      RSARevealRetryMachine.decode) none).toReal=3/4 := by
  have h:=clocks (n:=35) 6 5 16 1 (by decide) (by decide) (by decide) 1
    (permutes (p:=5) (q:=7) (d:=5) (by decide) (by decide) (by decide) rfl (by decide) 1)
  constructor
  · exact h.1.trans (by norm_num)
  · have u : ((1 : (ZMod 35)ˣ) : ZMod 35).val=1 := by decide
    rw [u] at h
    exact h.2.trans (by norm_num)
end Foundations.RSARevealSamplerGap
