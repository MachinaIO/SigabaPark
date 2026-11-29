import Mathlib
import Definitions.Def_WE_HGSW_LOHE

open AdvancedEncryption.WE.HGSWLOHE

/-- Exact linear cancellation and logarithmic noise bound for HGSW gadget evaluation under
arbitrary full-modulus coefficients `w_i ∈ ZMod q`. When each `w_i` admits a bit decomposition
`bits i` with `|bits i k| ≤ 1`, each error satisfies `|e i k| ≤ Be`, and `∑ i, w i * x i = 0`,
the gadget-evaluated ciphertext sum cancels `∑ w_i x_i` exactly modulo `q` and accumulates
integer noise of absolute value at most `N * L * Be` (independent of `q`). -/
theorem AdvancedEncryption.WE.HGSW_LOHE.hgsw_large_coeff_cancel
    (q N m L Be : ℕ)
    (A : Fin N → Matrix (Fin L) (Fin m) (ZMod q))
    (s : Fin m → ZMod q)
    (e : Fin N → Fin L → ℤ)
    (x w : Fin N → ZMod q)
    (bits : Fin N → Fin L → ℤ)
    (hbits : ∀ i : Fin N, isBitDecomp (w i) (bits i))
    (he : ∀ (i : Fin N) (k : Fin L), (e i k).natAbs ≤ Be)
    (hzero : ∑ i : Fin N, w i * x i = 0) :
    (∑ i : Fin N, hgswScalarEval (bits i) (hgswEnc (A i) s (e i) (x i)) =
      (∑ i : Fin N, ∑ k : Fin L, (bits i k : ZMod q) * ((A i).mulVec s k)) +
        ((∑ i : Fin N, hgswNoiseEval (bits i) (e i) : ℤ) : ZMod q)) ∧
    (∑ i : Fin N, hgswNoiseEval (bits i) (e i)).natAbs ≤ N * L * Be := by sorry
