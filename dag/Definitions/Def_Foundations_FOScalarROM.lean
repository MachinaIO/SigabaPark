import Definitions.Def_Foundations_ROMHashImpl
import Definitions.Def_Foundations_SigmaScalarDraw
import Definitions.Def_Foundations_LinearSigma_Plumbing
import Definitions.Def_Foundations_SigmaCoinDenominator

/-! # A field-valued FO oracle built from the shared bit-string oracle

At a fresh valid coordinate, decoding a t-bit reply modulo q introduces
explicit statistical error. At repeats the same reply is returned. For
q=3 no deterministic decoder of a single bounded ROM word can be exact. -/
namespace Foundations.FOScalarROM
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Probability.PMF ROM
noncomputable def read (q : ℕ) (w : Word) : ZMod q := val w

theorem scalar_law (q t : ℕ) [NeZero q] : (uniformWord t).map (read q) = SigmaScalarDraw.residue q t := by
  change (BitString.uniformList t).map ((Nat.cast : ℕ → ZMod q) ∘ val) = _
  rw [← PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp]
  rfl

theorem fresh (p : ROM.Params) (q : ℕ) [NeZero q] (x : Word) (s : ROM.State)
    (len : x.length ≤ p.maxInput) (hx : s.table.lookup x=none) :
    ((hash p true x s).map (fun r => read q r.1)) = SigmaScalarDraw.residue q p.outLen := by
  rw [hash_fresh _ _ _ _ len hx,PMF.map_comp]
  exact scalar_law ..

theorem error (p : ROM.Params) (q : ℕ) [NeZero q] (x : Word) (s : ROM.State)
    (len : x.length ≤ p.maxInput) (hx : s.table.lookup x=none) :
    dist ((hash p true x s).map (fun r => read q r.1)) (uniformOfFintype (ZMod q)) ≤
      ((2^p.outLen%q:ℕ):ℝ)/(2:ℝ)^p.outLen := by
  rw [fresh _ _ _ _ len hx]
  simpa [SigmaScalarDraw.residue] using dist_map_natCast_uniformOfFintype_le (2^p.outLen) q

/-- Per-guess bound for the fresh public ElGamal header. Injectivity of
the exponent encoder reduces any attainable header to a single scalar. -/
theorem unpredictable {G : Type} [Fintype G] (p : ROM.Params) (q : ℕ) [NeZero q]
    (gen : ZMod q ↪ G) (x : Word) (s : ROM.State) (len : x.length ≤ p.maxInput)
    (hx : s.table.lookup x=none) (b : ZMod q) :
    ((((hash p true x s).map (fun r => read q r.1)).map gen) (gen b)).toReal ≤
      (q:ℝ)⁻¹ + ((2^p.outLen%q:ℕ):ℝ)/(2:ℝ)^p.outLen := by
  let μ := (hash p true x s).map (fun r => read q r.1)
  have h := (abs_toOuterMeasure_toReal_sub_le_dist μ (uniformOfFintype (ZMod q)) {b}).trans
    (error p q x s len hx)
  rw [PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton,
    uniformOfFintype_apply,ZMod.card,ENNReal.toReal_inv,ENNReal.toReal_natCast] at h
  change ((μ.map gen) (gen b)).toReal ≤ _
  have same : (μ.map gen) (gen b) = μ b := by
    rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    have pre : gen ⁻¹' {gen b} = {b} := by ext i; simp
    rw [pre,PMF.toOuterMeasure_apply_singleton]
  rw [same]
  linarith [(abs_le.mp h).2]

theorem no_ternary (p : ROM.Params) (x : Word) (hx : x.length ≤ p.maxInput) (f : Word → ZMod 3) :
    (hash p true x empty).map (fun r => f r.1) ≠ uniformOfFintype (ZMod 3) := by
  rw [hash_fresh _ _ _ _ hx rfl,PMF.map_comp]
  intro h
  have he : ((LinearSigma.Generic.bits p.outLen).run []).map f = uniformOfFintype (ZMod 3) := by
    rw [LinearSigma.Generic.bits_run]; exact h
  have hd := SigmaCoinDenominator.divisor _ _ _ he
  rw [ZMod.card] at hd
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
end Foundations.FOScalarROM
