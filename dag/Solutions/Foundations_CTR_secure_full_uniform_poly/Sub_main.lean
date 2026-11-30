import Definitions.Def_Foundations_Mode_WordSizeP
import Definitions.Def_Foundations_CTR_LoopCostP
import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem solution : ∃ K D R E : ℕ, ∀ (s t k n m L : ℕ) (f : Impl PRF.sig),
    PRF.WellFormed (CTR.prfParams t k n m) f →
    ∃ c : Impl Cipher.sig, CTR.IsCTRImpl (CTR.params s k m L) (CTR.prfParams t k n m) f c ∧
      Cipher.cost c ≤ K*(s+t+k+n+m+L+1)^D*(PRF.cost f)^6 ∧ Cipher.Correct (CTR.params s k m L) c ∧
      (PRF.Secure (CTR.prfParams t k n m) f → 2^(s+4)*(R*(s+k+n+m+L+1)^E) ≤ 2^t →
        2^(4*s+15)*L^2 ≤ 2^(2*n) → CPACipher.CPASecure (CTR.params s k m L) c) := by
  obtain ⟨K,D,hi⟩ := CTRPad.impl_cost
  obtain ⟨R,E,hr⟩ := ModeFactors.Counter.factor
  refine ⟨K*64^D,3*D,R*64^E,3*E,?_⟩
  intro s t k n m L f hf
  let p := CTR.params s k m L
  let q := CTR.prfParams t k n m
  let c := CTRPad.impl p q L f
  have hc : CTR.IsCTRImpl p q f c := CTRPad.law p q L f hf rfl
    (fun _ h => (CTR.blocks_of_isMsg h).1) (fun _ h => (CTR.blocks_of_isMsg h).2)
  have hd := fun k x => CarterWegmanPoly.eval_pure q f k x
  refine ⟨c,hc, (hi ⟨p,q,L⟩ f).trans (Nat.mul_le_mul_right _ (ModeWord.lift (ModeWord.ctr s t k n m L))),CTR.correct_params s t k n m L f c hc hf hd,?_⟩
  intro hsec hg hn
  apply CTR.secure_params s t k n m L f c hc hf hd hsec _ hg hn
  intro A
  refine ⟨fun b => CTRR.machB p b n m L A,fun b => ?_,fun b => ?_⟩
  · exact CTRR.reductionLaw_machB p b n m L q rfl rfl
      (fun _ h => (CTR.blocks_of_isMsg h).1) (fun _ h => (CTR.blocks_of_isMsg h).2) A
  · apply (CTRR.cost_machB_le p b n m L A).trans
    apply Nat.mul_le_mul_right
    exact (hr ⟨p,b,n,m,L⟩).trans (ModeWord.lift (ModeWord.loss s k n m L))
