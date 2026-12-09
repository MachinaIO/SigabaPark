import Definitions.Def_Foundations_Mode_WordSizeP
import Definitions.Def_Foundations_CBC_ChainCostP

open Foundations SigabaNeo

theorem solution : ∃ K D R E : ℕ, ∀ (s t k n L : ℕ) (bc : Impl BlockCipher.sig),
    BlockCipher.Correct (PRPSwitch.bcParams t k n) bc →
    ∃ c : Impl Cipher.sig, CBC.IsCBCImpl (CBC.params s k n L) (PRPSwitch.bcParams t k n) bc c ∧
      Cipher.cost c ≤ K*(s+t+k+n+L+1)^D*(BlockCipher.cost bc)^6 ∧
      Cipher.Correct (CBC.params s k n L) c ∧
      (BlockCipher.Secure (PRPSwitch.bcParams t k n) bc →
        2^(s+4)*(R*(s+k+n+L+1)^E) ≤ 2^t →
        2^(4*s+17)*L^4 ≤ 2^(2*n) → CPACipher.CPASecure (CBC.params s k n L) c) := by
  obtain ⟨K,D,hi⟩ := CBCChain.impl_cost
  obtain ⟨R,E,hr⟩ := ModeFactors.Chain.factor
  refine ⟨K*512^D,3*D,R*512^E,3*E,?_⟩
  intro s t k n L bc hc
  let p := CBC.params s k n L
  let q := PRPSwitch.bcParams t k n
  let c := CBCChain.impl p q L bc
  have h : CBC.IsCBCImpl p q bc c := CBCChain.law p q L bc hc rfl
    (fun _ h => (CBC.blocks_of_isMsg h).1) (fun _ h => (CBC.blocks_of_isMsg h).2)
  refine ⟨c,h,(hi ⟨p,q,L⟩ bc).trans (Nat.mul_le_mul_right _ (ModeWord.lift (ModeWord.chain s t k n L))),CBC.correct_params s t k n L bc c h hc,?_⟩
  intro hs hgap hn
  apply CBC.secure_params s t k n L bc c h hc hs _ hgap hn
  intro A
  refine ⟨fun b => CBCR.machB p b n L A,fun b => ?_,fun b => ?_⟩
  · exact CBCR.reductionLaw_machB p b n L q rfl
      (fun _ h => (CBC.blocks_of_isMsg h).1) (fun _ h => (CBC.blocks_of_isMsg h).2) A
  · apply (CBCR.cost_machB_le p b n L A).trans
    apply Nat.mul_le_mul_right
    exact (hr ⟨p,b,n,0,L⟩).trans (by simpa only [ModeFactors.z,Nat.add_zero] using ModeWord.lift (K := R) (D := E) (ModeWord.chain_loss s k n L))
