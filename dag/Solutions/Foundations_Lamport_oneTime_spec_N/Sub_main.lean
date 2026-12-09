import Definitions.Def_Foundations_Lamport_SecurityN
import Theorems.Thm_Foundations_IterOneWay_eval_pure
import Theorems.Thm_Foundations_Lamport_impl_exists_poly
import Theorems.Thm_Foundations_Lamport_reduction_exists_poly

open SigabaNeo Foundations

theorem solution (p : Lamport.Params) (k t : ℕ) (hv : 1 ≤ p.msgLen)
    (ht : 2 * p.msgLen ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ g : Impl IterOneWay.sig,
      IterOneWay.WellDefined (Lamport.owParams k p.len) g →
      ∃ impl : Impl Signature.sig,
        Signature.cost impl ≤ C * IterOneWay.cost g ^ (2 * p.msgLen) ∧
        Signature.Correct (Lamport.sigParams p) impl ∧
        (IterOneWay.OneWayOnIterates (Lamport.owParams k p.len) g →
          (2 : ℝ) ^ p.secBits * (Lamport.posFactor (2 * p.msgLen) t *
            ((F * IterOneWay.cost g ^ (2 * p.msgLen) : ℕ) : ℝ)) ≤ 2 ^ k →
            Signature.QTimeSecure 1 (Lamport.sigParams p) impl) := by
  obtain ⟨C, hC⟩ := Lamport.impl_exists_poly p k
  obtain ⟨F, hF⟩ := Lamport.reduction_exists_poly p k t
  refine ⟨C, F, fun g hw => ?_⟩
  let f : List Bool → List Bool := fun x =>
    Classical.choose (IterOneWay.eval_pure (Lamport.owParams k p.len) g x)
  have hf : Lamport.Computes (Lamport.owParams k p.len) g f := fun x _ =>
    Classical.choose_spec (IterOneWay.eval_pure (Lamport.owParams k p.len) g x)
  have hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len :=
    Lamport.length_of_wellDefined hf hw
  obtain ⟨impl, hL, hcost⟩ := hC g f hf hfl
  refine ⟨impl, hcost, Lamport.correct_of_isLamportN p f impl hL, fun how hpar => ?_⟩
  have hc : (0 : ℝ) ≤ Lamport.posFactor (2 * p.msgLen) t := by
    unfold Lamport.posFactor
    positivity
  exact Lamport.oneTimeSecure_of_reductionLawN p k g f impl hv hf hL how
    (NumberKit.expSampler (2 * p.msgLen) t) (Lamport.posFactor (2 * p.msgLen) t) hc
    (Lamport.expSampler_posFactor (by omega) ht) (F * IterOneWay.cost g ^ (2 * p.msgLen))
    (fun A => hF g f hf hfl A) hpar
