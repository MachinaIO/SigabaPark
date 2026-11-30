import Definitions.Def_Foundations_BonehBoyenSignerLoss

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SignerLoss
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open scoped ENNReal

theorem solution (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t : ℕ)
    (hi : I.machine .sign = (RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (a b m : Fin g.q) (hm : m.val<2^l)
    (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H)
    (f : Word → ℝ≥0∞) (hf : ∀ w, f w ≤ 1) :
    ∑' w, (Signature.sign p I (RandomSigner.skWord g a b H) (toBits l m.val)) w * f w ≤
      ENNReal.ofReal (1+((g.q-1 : ℕ) : ℝ)/2^t) *
        ∑' s, (BB.sign g ⟨a,b,H⟩ m) s * f (SignMachine.signature g s.1 s.2) := by
  apply Foundations.BonehBoyen.SignerLoss.observation <;> assumption
