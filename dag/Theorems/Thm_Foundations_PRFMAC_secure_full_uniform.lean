import Definitions.Def_Foundations_PRFMAC_Machines
import Definitions.Def_Foundations_PRFMAC_TapeRed

open SigabaNeo Foundations

/-- Uniform (explicit) form of Boneh–Shoup Theorem 6.2 (the MAC of a secure PRF is secure),
replacing the quantifier order `∀ params, ∃ C R` of `Foundations.PRFMAC.secure_full`.

No constant is existentially chosen: the implementation cost factor is the named
`PRFMAC.macC λ λ' κ n m` and the reduction factor is the named `PRFMAC.TapeRed.redFactor λ κ n m`
of the tape-relay PRF adversary (`Def_Foundations_PRFMAC_TapeRed`), which keeps the queried
messages on a work tape. The statement also records `redFactor λ κ n m ≤ 2^40 (λ+κ+n+m+1)^6`.
Non-vacuity: the reduction factor does not depend on `λ'` nor on the PRF, and is polynomial in
`(λ, κ, n, m)`, so `2^(2λ+2) · redFactor ≤ 2^λ'` holds once `λ' ≥ 2λ + 42 + 6 log₂(λ+κ+n+m+1)`. -/
theorem Foundations.PRFMAC.secure_full_uniform (secBits secBits' keyLen inLen outLen : ℕ)
    (f : Impl PRF.sig) (hWF : PRF.WellFormed (PRFMAC.prfParams secBits' keyLen inLen outLen) f) :
    ∃ impl : Impl MAC.sig,
      PRFMAC.IsPRFMacImpl (PRFMAC.params secBits keyLen inLen)
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f impl ∧
      MAC.cost impl ≤ PRFMAC.macC secBits secBits' keyLen inLen outLen * PRF.cost f ∧
      MAC.Correct (PRFMAC.params secBits keyLen inLen) impl ∧
      PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen ≤
        2 ^ 40 * (secBits + keyLen + inLen + outLen + 1) ^ 6 ∧
      (PRF.Secure (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
        2 ^ (2 * secBits + 2) * PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen ≤
          2 ^ secBits' →
        secBits + 1 ≤ outLen → MAC.Secure (PRFMAC.params secBits keyLen inLen) impl) := by
  sorry
