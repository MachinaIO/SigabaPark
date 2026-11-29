import Definitions.Def_WE_NTRU_LOHE

open AdvancedEncryption.WE.NTRULOHE

/-- Honest zero-test cancellation for Zero-Free NTRU-LOHE: if `f * fInv = 1` and
`∑ i : Fin N, w i * x i = 0`, then multiplying the homomorphic linear evaluation by
`p_zt = h * f` cancels both `fInv` and the secret `z`, leaving `h * (∑ i, w i * g i)`. -/
theorem AdvancedEncryption.WE.NTRU_LOHE.ntru_zerotest_honest_cancel
    (R : Type*) [CommRing R] (N : ℕ) (f fInv h z : R) (w g x : Fin N → R)
    (hf : f * fInv = 1) (hwx : ∑ i : Fin N, w i * x i = 0) :
    ntruZeroTest (ntruZeroTestKey h f)
      (ntruLinearEval w (fun i => ntruEnc fInv z (g i) (x i))) =
    h * (∑ i : Fin N, w i * g i) := by
  sorry
