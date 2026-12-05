import Definitions.Def_Foundations_HashOffsetGame
import Definitions.Def_Foundations_DH_Machines

/-! # Fixed-bit masks for prediction hashing modulo an arbitrary positive integer
The key uses exactly t extra fair bits. Reduction modulo N changes the probability
of every prediction event by at most the multiplicative factor 1 + N/2^t. -/
namespace Foundations.ResidueMaskSampling
open SigabaNeo Cslib NumberKit HashPrediction
open scoped ENNReal

theorem cast_uniform (q : ℕ) [NeZero q] :
    (uniformZ q).map (fun r : ℕ => (r : ZMod q)) = Probability.PMF.uniformOfFintype (ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [uniformZ, PMF.map_comp]
    change (Probability.PMF.uniformOfFintype (Fin (n+1))).map _ = _
    convert Probability.PMF.uniformOfFintype_map_equiv (ZMod.finEquiv (n+1)).toEquiv using 2
    funext x
    exact ZMod.natCast_zmod_val (n := n+1) x

noncomputable def trial (p : UHF.DUFParams) (I : Impl UHF.sig) (m : Msg p.msgLens)
    (f : ZMod p.modulus → Msg p.msgLens × ZMod p.modulus) (pad : ZMod p.modulus) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    let H := UHF.hash I (UHF.dufParamsWord p) k
    (H m.val).bind fun u =>
      let t := UHF.digest p.modulus u + pad
      (H (f t).1.val).map fun v => decide ((f t).1.val ≠ m.val ∧ UHF.digest p.modulus v + pad = (f t).2)

noncomputable def game (p : UHF.DUFParams) (t : ℕ) (I : Impl UHF.sig) (m : Msg p.msgLens)
    (f : ZMod p.modulus → Msg p.msgLens × ZMod p.modulus) : PMF Bool :=
  (uniformWord t).bind fun w => trial p I m f ((Lattices.Algo.val w % p.modulus : ℕ) : ZMod p.modulus)

theorem success (p : UHF.DUFParams) [NeZero p.modulus] (t : ℕ) (I : Impl UHF.sig)
    (h : UHF.EpsDUF p I) (he : 0 ≤ p.eps) (m : Msg p.msgLens)
    (f : ZMod p.modulus → Msg p.msgLens × ZMod p.modulus) :
    prob (game p t I m f) (·=true) ≤ (1 + (p.modulus : ℝ)/2^t) * (p.eps : ℝ) := by
  let G := fun n : ℕ => trial p I m f (n : ZMod p.modulus)
  have realLaw : game p t I m f = (expSampler p.modulus t).bind G := by
    have eq := DHM.DHImpl.map_coins t p.modulus id
    simp only [PMF.map_id, id_eq] at eq
    rw [← eq,PMF.bind_map]
    rfl
  have idealLaw : (uniformZ p.modulus).bind G = masked p I m f := by
    change _ = _
    calc
      _ = ((uniformZ p.modulus).map (fun r : ℕ => (r : ZMod p.modulus))).bind (trial p I m f) := (PMF.bind_map ..).symm
      _ = _ := by
        rw [cast_uniform]
        unfold masked trial
        rw [PMF.bind_comm (Probability.PMF.uniformOfFintype _) (uniformWord p.keyLen)]
        apply congrArg (PMF.bind _)
        funext k
        exact PMF.bind_comm ..
  have bound := tsum_mul_le_of_dominated (expSampler_dominated (Nat.pos_of_ne_zero (NeZero.ne p.modulus)) t)
    (fun n => G n true) (fun n => (G n).coe_le_one true)
  simp only [ENNReal.ofReal_zero,add_zero,← PMF.bind_apply] at bound
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((PMF.bind _ _).apply_ne_top true)) bound
  rw [←realLaw,idealLaw,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at le
  rw [CarterWegman.prob_true]
  apply le.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [CarterWegman.prob_true] using HashOffsetGame.residue_bound p I h he m f

end Foundations.ResidueMaskSampling
