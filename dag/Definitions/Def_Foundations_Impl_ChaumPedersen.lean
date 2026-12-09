import Definitions.Def_Foundations_Impl_Okamoto_Linear

/-!
# ChaumPedersen's Sigma protocol

Boneh–Shoup §19.5.2, pp. 777–778. Every triple of subgroup elements is a statement. In exponent coordinates (u,v,w),
a witness b satisfies v=b and w=u*b. The statement word encodes (g^u,g^v,g^w).
-/

namespace Foundations.ChaumPedersen

open SigabaNeo DLog LinearSigma
open scoped ENNReal

variable (P : ZpParams) (hv : P.Valid)

def model : Model P.q (ZMod P.q) (ZMod P.q × ZMod P.q)
    (ZMod P.q × ZMod P.q × ZMod P.q) where
  xword := scalarWord P hv
  vword := pairWord (groupWord P hv) (groupWord P hv)
  yword := pairWord (groupWord P hv) (pairWord (groupWord P hv) (groupWord P hv))
  desc := (Schnorr.rel P).desc
  linear y := (LinearMap.id (R := ZMod P.q) (M := ZMod P.q)).prod (y.1 • LinearMap.id)
  target y := y.2

abbrev rel : SigmaProtocol.Relation := by
  letI := Schnorr.fact_q hv
  exact (model P hv).rel

/-- Equation (19.12) in the actual subgroup of ZMod P.p. -/
theorem relation_iff (a u v w : ZMod P.q) : (rel P hv).rel a (u,v,w) ↔
    Schnorr.gen P ^ a.val = groupElt P v ∧ groupElt P u ^ a.val = groupElt P w := by
  change (a,u*a) = (v,w) ↔ _
  rw [Prod.mk.injEq, ← groupElt_mul hv]
  exact and_congr (groupElt_injective hv).eq_iff.symm (groupElt_injective hv).eq_iff.symm

abbrev ProtocolLaws (p : SigmaProtocol.Params) (t : ℕ) (I : Impl SigmaProtocol.sig) : Prop := by
  letI := Schnorr.fact_q hv
  exact Laws (model P hv) p (draw P.q t) I

theorem properties (p : SigmaProtocol.Params) (t : ℕ) (I : Impl SigmaProtocol.sig)
    (hc : 2^p.chalLen ≤ P.q) (ht : P.q * 2^p.secBits ≤ 2^t)
    (hl : ProtocolLaws P hv p t I) :
    SigmaProtocol.Correct (rel P hv) p I ∧
    SigmaProtocol.SpecialSound (rel P hv) p I ∧
    SigmaProtocol.SpecialSHVZK (rel P hv) p I := by
  letI := Schnorr.fact_q hv
  refine ⟨correct (M := model P hv) hl, sound (M := model P hv) hl hc, shvzk (M := model P hv) hl ?_⟩
  intro s f E
  obtain ⟨h₁,h₂⟩ := draw_shift t s f E
  have hb := Schnorr.div_le_eps (le_refl _) ht
  exact ⟨h₁.trans (add_le_add le_rfl hb), h₂.trans (add_le_add le_rfl hb)⟩

end Foundations.ChaumPedersen
