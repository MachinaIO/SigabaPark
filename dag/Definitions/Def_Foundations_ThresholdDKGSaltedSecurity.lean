import Definitions.Def_Foundations_ThresholdDKGSaltedDelivery
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! Real dealer witnesses and the public DKG simulator in a single experiment,
including the accumulated proof-programming and ciphertext hybrid errors. -/
namespace Foundations.ThresholdDKGSaltedSecurity
open ThresholdDKGSaltedDelivery
open SigabaNeo Cslib Cslib.Probability Cslib.Probability.PMF ROM
open ThresholdVESSDistributed ThresholdDKGDistributedGame ThresholdDKGTranscript
open ThresholdFeldmanSharing ThresholdElGamalFull
open ThresholdDKGPublicSim (Vec)
open scoped ENNReal
variable {q P N k d h J : ℕ} [Fact q.Prime] [NeZero P] {S : Type}
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] [DecidableEq (Additive H)]
variable (g : (Additive H)) (keys : S → Fin N → (Additive H)) (x : Fin N → ZMod q) (enum : Fin J ≃ Dealers h × Fin N)
variable (mal : S → Vec q k)
variable (env : Environment q N k d h S (Additive H))

theorem security (setup : PMF S) (L : Finset (Fin N)) (w b t n : ℕ) (hw : 2*P≤2^w)
    (hp : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (hash : ROM.Params) (s : ROM.State) (ids : List (Dealers h))
    (hg : (Multiplicative.ofAdd g)^q=1) (ε : ℝ)
    (bound : ∀ i : Fin J,
      let E := ThresholdDKGEncryptionHybrid.embed (seed setup)
        (encryptAt enum (enc (draw (d:=d) g keys))) (replaceAt L enum) (plain x enum) 0
        (observe (Multiplicative.ofAdd g) x enum mal (release H g keys x env w b t n hash s ids)) i
      |(E false true).toReal-(E true true).toReal|≤ε) :
    |(actual H g keys x enum mal env w b n hash s ids setup true).toReal-
      (ThresholdDKGDistributedGame.ideal (Multiplicative.ofAdd g) x L enum (enc (draw (d:=d) g keys)) mal setup
        (release H g keys x env w b t n hash s ids) true).toReal|≤
      ids.length*((s.table.length+ids.length:ℕ)*((2:ℝ)^n)⁻¹+(3*(N*d)+N : ℕ)*((q:ℝ)/2^t))+J*ε := by
  have sub := substitution H g keys x enum mal env setup L w b t n hw hp hb hd hash s ids
  let e : ℝ := ids.length*((s.table.length+ids.length:ℕ)*((2:ℝ)^n)⁻¹+(3*(N*d)+N : ℕ)*((q:ℝ)/2^t))
  have he : 0≤e := by dsimp [e];positivity
  have cast : ENNReal.ofReal e = ids.length*((s.table.length+ids.length:ℕ)*((2:ℝ≥0∞)^n)⁻¹+(3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
    dsimp [e]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_div_of_pos (by positivity)]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity : (0:ℝ)≤2), ENNReal.ofReal_ofNat]
  rw [←cast] at sub
  have hs := sub.abs_toReal_sub_le he ({true} : Set Bool)
  simp only [PMF.toOuterMeasure_apply_singleton] at hs
  exact (abs_sub_le ..).trans (add_le_add hs
    (ThresholdDKGDistributedGame.security _ x L enum _ mal hg setup _ ε bound))
end Foundations.ThresholdDKGSaltedSecurity
