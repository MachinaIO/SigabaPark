import Definitions.Def_Foundations_Impl_Winternitz
import Theorems.Thm_Foundations_IterOneWay_eval_pure
import Theorems.Thm_Foundations_Winternitz_impl_exists_loop
import Theorems.Thm_Foundations_Winternitz_reduction_exists_one_pos
import Definitions.Def_Foundations_Winternitz_ReductionOne

open SigabaNeo Foundations

theorem solution (p : Winternitz.Params) (P : List Bool → List ℕ)
    (k t : ℕ) (hv : 1 ≤ p.msgLen) (hn : 0 < p.len) (hR : Winternitz.IntoRange p.msgLen p.iters p.chains P)
    (hDF : Winternitz.DominationFree p.msgLen P) (ht : p.chains * p.iters ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ g : Impl IterOneWay.sig,
      IterOneWay.WellDefined (Winternitz.owParams k p) g →
      (∀ x x' : List Bool, x.length = p.len → x'.length = p.len →
        IterOneWay.eval (Winternitz.owParams k p) g x =
          IterOneWay.eval (Winternitz.owParams k p) g x' → x = x') →
      ∃ impl : Impl Signature.sig,
        Signature.cost impl ≤ C * IterOneWay.cost g ^ 6 ∧
        Signature.Correct (Winternitz.sigParams p) impl ∧
        (IterOneWay.OneWayOnIterates (Winternitz.owParams k p) g →
          (2 : ℝ) ^ p.secBits * (Lamport.posFactor (p.chains * p.iters) t *
            ((F * IterOneWay.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ k →
            Signature.QTimeSecure 1 (Winternitz.sigParams p) impl) := by
  obtain ⟨C, hC⟩ := Winternitz.impl_exists_loop p k P hR hn
  have hd : 0 < p.iters := by
    have := Winternitz.one_le_positions p P hv hR hDF
    rcases Nat.eq_zero_or_pos p.iters with h | h
    · rw [h, Nat.mul_zero] at this; omega
    · exact h
  obtain ⟨F, hF⟩ := Winternitz.reduction_exists_one_pos p k t P hR hn hd
  refine ⟨C, F, fun g hw hinj => ?_⟩
  let f : List Bool → List Bool := fun x =>
    Classical.choose (IterOneWay.eval_pure (Winternitz.owParams k p) g x)
  have hf : Lamport.Computes (Winternitz.owParams k p) g f := fun x _ =>
    Classical.choose_spec (IterOneWay.eval_pure (Winternitz.owParams k p) g x)
  have hfl : Winternitz.LenPres p.len f := Winternitz.lenPres_of_wellDefined hf hw
  have hfi : Winternitz.InjOn p.len f := Winternitz.injOn_of_eval hf hinj
  obtain ⟨impl, hL, hcost⟩ := hC g f hf hfl
  refine ⟨impl, hcost, Winternitz.correct_of_isWinternitzN p P f impl hR hfl hL,
    fun how hpar => ?_⟩
  have hc : (0 : ℝ) ≤ Lamport.posFactor (p.chains * p.iters) t := by
    unfold Lamport.posFactor
    positivity
  exact Winternitz.oneTimeSecure_of_reduction p k g f P impl hv hR hDF hf hfl hfi hL how
    (NumberKit.expSampler (p.chains * p.iters) t) (Lamport.posFactor (p.chains * p.iters) t) hc
    (Lamport.expSampler_posFactor (Winternitz.one_le_positions p P hv hR hDF) ht)
    (F * IterOneWay.cost g ^ 6) (fun A => (hF g f hf hfl hfi A).imp fun B hB =>
      ⟨Winternitz.reductionLaw_of_one p _ g f P hfl hfi _ A B hB.1, hB.2⟩) hpar
