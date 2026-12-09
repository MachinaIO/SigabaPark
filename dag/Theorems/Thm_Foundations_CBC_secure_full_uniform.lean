import Definitions.Def_Foundations_Impl_CBC_Bound
import Definitions.Def_Foundations_CBC_LoopImpl
import Definitions.Def_Foundations_CBC_RedFinal

open SigabaNeo Foundations

/-- Uniform (explicit) form of Boneh–Shoup Theorem 5.4 (CBC mode), replacing the quantifier order
`∀ params, ∃ K d R` of `Foundations.CBC.secure_full` / `secure_full_loop`.

There is no existential constant at all: the reduction factor is the named factor
`CBCR.RB p false n ℓ + CBCR.RB p true n ℓ` of the explicit block-cipher adversaries `B_0, B_1`
(`Def_Foundations_CBC_RedFinal`), and the implementation cost is `CBCL.cbcLK p pB ℓ · cost(E, D)^6`
(`Def_Foundations_CBC_LoopImpl`). Non-vacuity: the reduction factor is fixed (not chosen by the
prover) and depends neither on the block cipher's security level `λ'` nor on `(E, D)`; it is a term
built from the sizes and clocks of the handler routine of `B_b` and the length of the cipher's
parameter word, so it grows with `(λ, κ, n, ℓ)` only. If it is polynomial in these (as its
construction suggests; not proved here), then for `κ, n, ℓ` polynomial in `λ` the hypothesis
`2^(λ+4) · R ≤ 2^λ'` holds as soon as `λ' ≥ λ + O(log λ)`.
-/
theorem Foundations.CBC.secure_full_uniform (secBits secBits' keyLen blockLen maxBlocks : ℕ)
    (bc : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc) :
    ∃ impl : Impl Cipher.sig,
      CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl ∧
      Cipher.cost impl ≤ CBCL.cbcLK (CBC.params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) maxBlocks * BlockCipher.cost bc ^ 6 ∧
      Cipher.Correct (CBC.params secBits keyLen blockLen maxBlocks) impl ∧
      (BlockCipher.Secure (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
        2 ^ (secBits + 4) *
            (CBCR.RB (CBC.params secBits keyLen blockLen maxBlocks) false blockLen maxBlocks +
              CBCR.RB (CBC.params secBits keyLen blockLen maxBlocks) true blockLen maxBlocks) ≤
          2 ^ secBits' →
        2 ^ (4 * secBits + 17) * maxBlocks ^ 4 ≤ 2 ^ (2 * blockLen) →
        CPACipher.CPASecure (CBC.params secBits keyLen blockLen maxBlocks) impl) := by
  sorry
