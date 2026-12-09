import Definitions.Def_Foundations_Impl_Okamoto_Linear

/-!
# Okamoto's Sigma protocol

Boneh–Shoup §19.5.1, pp. 775–777. The system parameter h is indexed by its exponent for the mathematical model.
Its published word encodes the group element g^h. A witness (a,b) represents g^(a+h*b).
-/

namespace Foundations.Okamoto

open SigabaNeo DLog LinearSigma
open scoped ENNReal

variable (P : ZpParams) (hv : P.Valid) (h : ZMod P.q)

def model : Model P.q (ZMod P.q × ZMod P.q) (ZMod P.q) (ZMod P.q) where
  xword := pairWord (scalarWord P hv) (scalarWord P hv)
  vword := groupWord P hv
  yword := groupWord P hv
  desc := encodeTuple [(Schnorr.rel P).desc, groupWord P hv h]
  linear _ := LinearMap.fst _ _ _ + h • LinearMap.snd _ _ _
  target := id

/-- Independent t-bit draws for the two coordinates. -/
noncomputable def drawPair (q t : ℕ) : PMF (ZMod q × ZMod q) :=
  (draw q t).bind fun a => (draw q t).map fun b => (a,b)

private theorem bind_bound {A B : Type} (μ : PMF A) (f g : A → PMF B) (E : Set B)
    (ε : ℝ≥0∞) (h : ∀ a, (f a).toOuterMeasure E ≤ (g a).toOuterMeasure E + ε) :
    (μ.bind f).toOuterMeasure E ≤ (μ.bind g).toOuterMeasure E + ε := by
  simp only [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' a, μ a * ((g a).toOuterMeasure E + ε) := ENNReal.tsum_le_tsum fun a => by gcongr; apply h
       _ = _ := by simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem swap {A B : Type} (μ : PMF A) (f : A → A → B) :
    (μ.bind fun a => μ.map (f a)) = μ.bind fun b => μ.map fun a => f a b :=
  PMF.bind_comm μ μ (fun a b => PMF.pure (f a b))

theorem drawPair_shift {q : ℕ} [NeZero q] {B : Type} (t : ℕ)
    (v : ZMod q × ZMod q) (f : ZMod q × ZMod q → B) :
    SigmaProtocol.StatClose ((drawPair q t).map f) ((drawPair q t).map fun r => f (r+v))
      (((q+q : ℕ) : ℝ≥0∞) / 2^t) := by
  intro E
  let μ := draw q t
  let ε := (q : ℝ≥0∞) / 2^t
  let F (a b : ZMod q) := f (a,b)
  let G (a b : ZMod q) := F a (b+v.2)
  let H (a b : ZMod q) := G (a+v.1) b
  have bnd (K L : ZMod q → ZMod q → B)
      (h : ∀ a, SigmaProtocol.StatClose (μ.map (K a)) (μ.map (L a)) ε) :
      (μ.bind fun a => μ.map (K a)).toOuterMeasure E ≤ (μ.bind fun a => μ.map (L a)).toOuterMeasure E + ε ∧
      (μ.bind fun a => μ.map (L a)).toOuterMeasure E ≤ (μ.bind fun a => μ.map (K a)).toOuterMeasure E + ε :=
    ⟨bind_bound _ _ _ _ _ fun a => (h a E).1, bind_bound _ _ _ _ _ fun a => (h a E).2⟩
  have h₁ := bnd F G fun a => draw_shift t v.2 (F a)
  have h₂ := bnd (fun b a => G a b) (fun b a => H a b) fun b => draw_shift t v.1 (fun a => G a b)
  rw [← swap μ G, ← swap μ H] at h₂
  simp only [Nat.cast_add, ENNReal.add_div, drawPair, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change _ ≤ (μ.bind fun a => μ.map (H a)).toOuterMeasure E + (ε+ε) ∧
    _ ≤ (μ.bind fun a => μ.map (F a)).toOuterMeasure E + (ε+ε)
  rw [← add_assoc, ← add_assoc]
  exact ⟨h₁.1.trans (add_le_add h₂.1 le_rfl), h₂.2.trans (add_le_add h₁.2 le_rfl)⟩

abbrev rel : SigmaProtocol.Relation := by
  letI := Schnorr.fact_q hv
  exact (model P hv h).rel

/-- Equation (19.11) in the actual subgroup of ZMod P.p. -/
theorem relation_iff (a b y : ZMod P.q) : (rel P hv h).rel (a,b) y ↔
    Schnorr.gen P ^ a.val * groupElt P h ^ b.val = groupElt P y := by
  change a+h*b = y ↔ _
  rw [← (groupElt_injective hv).eq_iff, groupElt_add hv, groupElt_mul hv]
  rfl

abbrev ProtocolLaws (p : SigmaProtocol.Params) (t : ℕ) (I : Impl SigmaProtocol.sig) : Prop := by
  letI := Schnorr.fact_q hv
  exact Laws (model P hv h) p (drawPair P.q t) I

theorem properties (p : SigmaProtocol.Params) (t : ℕ) (I : Impl SigmaProtocol.sig)
    (hc : 2^p.chalLen ≤ P.q) (ht : (P.q + P.q) * 2^p.secBits ≤ 2^t)
    (hl : ProtocolLaws P hv h p t I) :
    SigmaProtocol.Correct (rel P hv h) p I ∧
    SigmaProtocol.SpecialSound (rel P hv h) p I ∧
    SigmaProtocol.SpecialSHVZK (rel P hv h) p I := by
  letI := Schnorr.fact_q hv
  refine ⟨correct (M := model P hv h) hl, sound (M := model P hv h) hl hc, shvzk (M := model P hv h) hl ?_⟩
  intro s f E
  obtain ⟨h₁,h₂⟩ := drawPair_shift t s f E
  have hb := Schnorr.div_le_eps (le_refl _) ht
  exact ⟨h₁.trans (add_le_add le_rfl hb), h₂.trans (add_le_add le_rfl hb)⟩

end Foundations.Okamoto
