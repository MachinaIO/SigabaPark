import Definitions.Def_Foundations_CTR_LoopCostP
import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem solution : ∃ K D : ℕ, ∀ (s t k n m L : ℕ) (f : Impl PRF.sig),
    PRF.WellFormed (CTR.prfParams t k n m) f →
    ∃ c : Impl Cipher.sig, CTR.IsCTRImpl (CTR.params s k m L) (CTR.prfParams t k n m) f c ∧
      Cipher.cost c ≤ K*((Cipher.paramsWord (CTR.params s k m L)).length+(PRF.paramsWord (CTR.prfParams t k n m)).length+k+n+m+L+1)^D*(PRF.cost f)^6 ∧ Cipher.Correct (CTR.params s k m L) c ∧
      (PRF.Secure (CTR.prfParams t k n m) f → 2^(s+4)*((CTRR.RB (CTR.params s k m L) false n m L+CTRR.RB (CTR.params s k m L) true n m L)) ≤ 2^t →
        2^(4*s+15)*L^2 ≤ 2^(2*n) → CPACipher.CPASecure (CTR.params s k m L) c) := by
  obtain ⟨K,D,hi⟩ := CTRPad.impl_cost
  refine ⟨K,D,?_⟩
  intro s t k n m L f hf
  let p := CTR.params s k m L
  let q := CTR.prfParams t k n m
  let c := CTRPad.impl p q L f
  have hc : CTR.IsCTRImpl p q f c := CTRPad.law p q L f hf rfl
    (fun _ h => (CTR.blocks_of_isMsg h).1) (fun _ h => (CTR.blocks_of_isMsg h).2)
  have hd := fun k x => CarterWegmanPoly.eval_pure q f k x
  refine ⟨c,hc, hi ⟨p,q,L⟩ f,CTR.correct_params s t k n m L f c hc hf hd,?_⟩
  intro hsec hg hn
  apply CTR.secure_params s t k n m L f c hc hf hd hsec _ hg hn
  intro A
  refine ⟨fun b => CTRR.machB p b n m L A,fun b => ?_,fun b => ?_⟩
  · exact CTRR.reductionLaw_machB p b n m L q rfl rfl
      (fun _ h => (CTR.blocks_of_isMsg h).1) (fun _ h => (CTR.blocks_of_isMsg h).2) A
  · apply (CTRR.cost_machB_le p b n m L A).trans
    apply Nat.mul_le_mul_right
    change CTRR.RB p b n m L ≤ CTRR.RB p false n m L + CTRR.RB p true n m L
    cases b <;> omega
