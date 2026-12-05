import Definitions.Def_Foundations_Impl_CTR
import Theorems.Thm_Foundations_PRFMAC_eval_pure

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ)
    (f : Impl PRF.sig) (impl : Impl Cipher.sig)
    (h : CTR.IsCTRImpl (CTR.params secBits keyLen outLen maxBlocks)
      (CTR.prfParams secBits' keyLen blockLen outLen) f impl)
    (hWF : PRF.WellFormed (CTR.prfParams secBits' keyLen blockLen outLen) f)
    (hℓ : maxBlocks ≤ 2 ^ blockLen) (A : Machine 1) (B : Bool → Machine 1)
    (hB : ∀ b, CTR.ReductionLaw (CTR.params secBits keyLen outLen maxBlocks)
      (CTR.prfParams secBits' keyLen blockLen outLen) A b (B b)) :
    |outputsOne (CPACipher.cpaExp (CTR.params secBits keyLen outLen maxBlocks)
        (Cipher.enc (CTR.params secBits keyLen outLen maxBlocks) impl) false A) -
      outputsOne (CPACipher.cpaExp (CTR.params secBits keyLen outLen maxBlocks)
        (Cipher.enc (CTR.params secBits keyLen outLen maxBlocks) impl) true A)| ≤
      |CTR.prfAdv (CTR.prfParams secBits' keyLen blockLen outLen) f (B false)| +
        |CTR.prfAdv (CTR.prfParams secBits' keyLen blockLen outLen) f (B true)| +
        2 * ((A.time.choose 2 * (2 * maxBlocks - 1) : ℕ) / 2 ^ blockLen : ℝ) :=
  CTR.cpaAdv_le_params secBits secBits' keyLen blockLen outLen maxBlocks f impl h hWF
    (fun k x => PRFMAC.eval_pure (CTR.prfParams secBits' keyLen blockLen outLen) f k x) hℓ A B hB
