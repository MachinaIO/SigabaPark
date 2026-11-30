import Definitions.Def_Foundations_BonehBoyenRandomSigner
import Definitions.Def_Foundations_Signature

/-! # Loss of bounded denominator sampling at the Signature interface -/
namespace Foundations.BonehBoyen.SignerLoss
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open scoped ENNReal

/-- Any implementation using this tape program for its signing slot has the
following law after the primitive's one-field output decoder. -/
theorem signature_run (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t : ℕ)
    (hi : I.machine .sign = (RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (a b m : Fin g.q) (hm : m.val<2^l)
    (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H) :
    Signature.sign p I (RandomSigner.skWord g a b H) (toBits l m.val) =
      (NumberKit.expSampler (g.q-1) t).map fun j =>
        SignMachine.signature g (SignMachine.nonce g a b m (j+1)) (g.curve.smul (inverse g (j+1)) H) := by
  unfold Signature.sign out1 Impl.run
  rw [hi, RandomSigner.run g hv hq _ l t hl a b m hm H hH,PMF.map_comp,PMF.map_comp]
  congr 1
  funext j
  dsimp only [Function.comp_apply]
  change (decodeTuple 1 (encodeTuple [_])).getD 0 [] = _
  rw [show ∀ w : Word, decodeTuple 1 (encodeTuple [w])=[w] from fun w => decodeTuple_encodeTuple [w]]
  rfl

/-- The multiplicative loss applies to every bounded observation, including
a continuation that depends on the exposed signature. -/
theorem observation (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t : ℕ)
    (hi : I.machine .sign = (RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (a b m : Fin g.q) (hm : m.val<2^l)
    (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H)
    (f : Word → ℝ≥0∞) (hf : ∀ w, f w ≤ 1) :
    ∑' w, (Signature.sign p I (RandomSigner.skWord g a b H) (toBits l m.val)) w * f w ≤
      ENNReal.ofReal (1+((g.q-1 : ℕ) : ℝ)/2^t) *
        ∑' s, (BB.sign g ⟨a,b,H⟩ m) s * f (SignMachine.signature g s.1 s.2) := by
  rw [signature_run g hv hq p I l t hi hl a b m hm H hH,NumberKit.tsum_map_mul]
  let obs := fun j => f (SignMachine.signature g (SignMachine.nonce g a b m (j+1))
    (g.curve.smul (inverse g (j+1)) H))
  have bound := NumberKit.tsum_mul_le_of_dominated
    (NumberKit.expSampler_dominated (by omega : 1≤g.q-1) t) obs (fun _ => hf _)
  simp only [ENNReal.ofReal_zero,add_zero] at bound
  apply bound.trans_eq
  congr 1
  have ideal : BB.sign g ⟨a,b,H⟩ m = (nonzeroScalar g).map
      (fun d => (SignMachine.nonce g a b m d,g.curve.smul (inverse g d) H)) := rfl
  rw [ideal,NumberKit.tsum_map_mul,nonzeroScalar,NumberKit.tsum_map_mul,
    NumberKit.uniformZ,NumberKit.tsum_map_mul]
  have same (q : ℕ) (F : ℕ → ℝ≥0∞) :
      (∑' j : Fin (q-1-1+1), (Probability.PMF.uniformOfFintype _ j) * F j.val) =
      ∑' j : Fin (q-2+1), (Probability.PMF.uniformOfFintype _ j) * F j.val := by
    cases q with
    | zero => rfl
    | succ q => cases q <;> rfl
  exact same g.q obs
end Foundations.BonehBoyen.SignerLoss
