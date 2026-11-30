import Definitions.Def_Foundations_HashOffsetGame
import CslibFrontier.Crypto.Protocols.MAC.CarterWegman

/-! # Prediction of nonce-based Carter–Wegman tags
The native difference-universality game supplies the seed and the deterministic
hash evaluation. The nonce-based game admits adaptive queries and strong freshness. -/
namespace Foundations.NonceHashHybrid
open SigabaNeo Cslib Cslib.Probability HashPrediction
open Cslib.Crypto.Protocols.CarterWegman
open scoped ENNReal

noncomputable def hash (p : UHF.DUFParams) (I : Impl UHF.sig) (k : Word) (m : Msg p.msgLens) :=
  UHF.digest p.modulus (CarterWegmanPoly.hash_pure I (UHF.dufParamsWord p) k m.val).choose

theorem delta (p : UHF.DUFParams) (I : Impl UHF.sig) (h : UHF.EpsDUF p I) (hn : 0 ≤ p.eps) :
    IsDeltaUniversalHash (uniformWord p.keyLen) (hash p I) (ENNReal.ofReal (p.eps : ℝ)) := by
  intro m v ne d
  have win := h v.val m.val v.property m.property (fun e => ne (Subtype.ext e.symm)) d
  have eq : UHF.differenceLaw p I v.val m.val d = (uniformWord p.keyLen).map
      (fun k => decide (hash p I k m - hash p I k v = d)) := by
    rw [UHF.differenceLaw,← PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext k
    rw [(CarterWegmanPoly.hash_pure I (UHF.dufParamsWord p) k v.val).choose_spec,
      (CarterWegmanPoly.hash_pure I (UHF.dufParamsWord p) k m.val).choose_spec,PMF.pure_bind,PMF.pure_map]
    rfl
  rw [eq] at win
  unfold prob at win
  rw [PMF.toOuterMeasure_map_apply] at win
  apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by exact_mod_cast hn)).mpr
  simpa [Set.preimage] using win

theorem bound {N : Type} [Fintype N] [DecidableEq N] (p : UHF.DUFParams) [NeZero p.modulus]
    (I : Impl UHF.sig) (h : UHF.EpsDUF p I) (hn : 0 ≤ p.eps) (F : PMF (N → ZMod p.modulus))
    (a : NonceForger (Msg p.msgLens) N (ZMod p.modulus)) :
    let D := nonceFnDistinguisher (uniformWord p.keyLen) (hash p I) a
    let U := Probability.PMF.uniformOfFintype (N → ZMod p.modulus)
    prob (maskedNonceStrongGame (uniformWord p.keyLen) F (hash p I) a) (·=true) ≤
      |prob (F.bind D) (·=true) - prob (U.bind D) (·=true)| + max (p.eps : ℝ) (1/(p.modulus:ℝ)) := by
  dsimp only
  have hi := nonceStrongGame_le_max (delta p I h hn) a
  have le := ENNReal.toReal_mono (show max (ENNReal.ofReal (p.eps:ℝ)) (Fintype.card (ZMod p.modulus) : ℝ≥0∞)⁻¹ ≠ ⊤ by simp [NeZero.ne p.modulus]) hi
  rw [← maskedNonceStrongGame_eq_bind_nonceFnDistinguisher,← maskedNonceStrongGame_eq_bind_nonceFnDistinguisher]
  simp only [CarterWegman.prob_true]
  have maxEq : (max (ENNReal.ofReal (p.eps:ℝ)) (Fintype.card (ZMod p.modulus) : ℝ≥0∞)⁻¹).toReal =
      max (p.eps:ℝ) (1/(p.modulus:ℝ)) := by
    rw [ENNReal.toReal_max (by simp) (by simp [NeZero.ne p.modulus])]
    simp [one_div,ENNReal.toReal_ofReal (by exact_mod_cast hn : (0:ℝ)≤p.eps)]
  rw [maxEq] at le
  change _ ≤ |(maskedNonceStrongGame (uniformWord p.keyLen) F (hash p I) a true).toReal - (nonceStrongGame (uniformWord p.keyLen) (hash p I) a true).toReal| + _
  linarith [le_abs_self ((maskedNonceStrongGame (uniformWord p.keyLen) F (hash p I) a true).toReal -
      (nonceStrongGame (uniformWord p.keyLen) (hash p I) a true).toReal)]

end Foundations.NonceHashHybrid
