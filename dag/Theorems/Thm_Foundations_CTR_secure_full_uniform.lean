import Definitions.Def_Foundations_Impl_CTR
import Definitions.Def_Foundations_CTR_Impl
import Definitions.Def_Foundations_CTR_RedFinal

open SigabaNeo Foundations

/-- Uniform (explicit) form of Boneh–Shoup Theorem 5.3 (CTR mode), replacing the quantifier order
`∀ params, ∃ K d R` of `Foundations.CTR.secure_full`.

There is no existential constant: the reduction factor is the named factor
`CTRR.RB p false n m ℓ + CTRR.RB p true n m ℓ` of the explicit PRF adversaries `B_0, B_1`
(`Def_Foundations_CTR_RedFinal`), and the implementation cost is `CTRI.ctrK p pF ℓ · cost(F)^ℓ`
(`Def_Foundations_CTR_Impl`; the only CTR implementation available unrolls the `ℓ` blocks, so its
cost exponent is `ℓ`, an efficiency weakness only). Non-vacuity: the reduction factor is fixed
(not chosen by the prover) and depends neither on the PRF's security level `λ'` nor on `F`; it is
a term built from the sizes and clocks of the handler routine of `B_b` and the length of the
cipher's parameter word, so it grows with `(λ, κ, n, m, ℓ)` only. If it is polynomial in these
(as its construction suggests; not proved here), then for `κ, n, m, ℓ` polynomial in `λ` the
hypothesis `2^(λ+4) · R ≤ 2^λ'` holds as soon as `λ' ≥ λ + O(log λ)`. -/
theorem Foundations.CTR.secure_full_uniform (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ)
    (f : Impl PRF.sig)
    (hWF : PRF.WellFormed (CTR.prfParams secBits' keyLen blockLen outLen) f) :
    ∃ impl : Impl Cipher.sig,
      CTR.IsCTRImpl (CTR.params secBits keyLen outLen maxBlocks)
        (CTR.prfParams secBits' keyLen blockLen outLen) f impl ∧
      Cipher.cost impl ≤ CTRI.ctrK (CTR.params secBits keyLen outLen maxBlocks)
        (CTR.prfParams secBits' keyLen blockLen outLen) maxBlocks * PRF.cost f ^ maxBlocks ∧
      Cipher.Correct (CTR.params secBits keyLen outLen maxBlocks) impl ∧
      (PRF.Secure (CTR.prfParams secBits' keyLen blockLen outLen) f →
        2 ^ (secBits + 4) *
            (CTRR.RB (CTR.params secBits keyLen outLen maxBlocks) false blockLen outLen maxBlocks +
              CTRR.RB (CTR.params secBits keyLen outLen maxBlocks) true blockLen outLen
                maxBlocks) ≤ 2 ^ secBits' →
        2 ^ (4 * secBits + 15) * maxBlocks ^ 2 ≤ 2 ^ (2 * blockLen) →
        CPACipher.CPASecure (CTR.params secBits keyLen outLen maxBlocks) impl) := by
  sorry
