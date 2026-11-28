import Definitions.Def_DecomposedLWE
import Mathlib

/-!
# Cryptanalysis Audit of Hidden-Power Vandermonde Decomposed LWE

Formalizes the shared-`B` exact integer right-kernel distinguishing functional
against off-diagonal samples of `DecomposedLWE` and `VandermondeDLWE`.

For any row `i`, the off-diagonal blocks `y_{i,j} = sᵀ A_i B_j + e_{i,j}` (`j ≠ i`)
share the public short integer matrices `B_j ∈ ℤ^{m × n}`. Any exact integer
right-kernel vector `v = (v_0, …, v_{t-1}) ∈ ℤ^{t · n}` satisfying
`∑_j B_j v_j = 0` over `ℤ` annihilates the entire signal `sᵀ A_i B_j` (regardless of
`s`, `A_i`, or `r`), leaving only the residual noise `⟨e, v⟩ mod q`.
-/

namespace AdvancedEncryption.WE.VandermondeDLWE.Audit

open AdvancedEncryption.WE.Assumptions

/-- An off-diagonal row `i` of a Decomposed LWE or Vandermonde Decomposed LWE instance:
`y_j(l) = (∑ a, ∑ u, s a * A a u * (B j u l : ZMod p.q)) + (e j l : ZMod p.q)`. -/
def offDiagSample (p : DecomposedLWE.Params)
    (A : Matrix (Fin p.k) (Fin p.m) (ZMod p.q))
    (B : Fin p.t → Matrix (Fin p.m) (Fin p.n) ℤ)
    (s : Fin p.k → ZMod p.q)
    (e : Fin p.t → Fin p.n → ℤ)
    (j : Fin p.t) (l : Fin p.n) : ZMod p.q :=
  (∑ a : Fin p.k, ∑ u : Fin p.m, s a * A a u * (B j u l : ZMod p.q)) + (e j l : ZMod p.q)

/-- Exact integer right-kernel condition for the concatenated public matrix
`[B_0 | ... | B_{t-1}] ∈ ℤ^{m × (t · n)}`: for every row `u : Fin p.m`,
`∑ j, ∑ l, B j u l * v j l = 0` over `ℤ`. -/
def IsRightKernel (p : DecomposedLWE.Params)
    (B : Fin p.t → Matrix (Fin p.m) (Fin p.n) ℤ)
    (v : Fin p.t → Fin p.n → ℤ) : Prop :=
  ∀ u : Fin p.m, ∑ j : Fin p.t, ∑ l : Fin p.n, B j u l * v j l = 0

/-- Linear distinguishing functional evaluating `⟨y, v⟩ mod q` on a row `y` of blocks. -/
def kernelLinearTest (p : DecomposedLWE.Params)
    (y : Fin p.t → Fin p.n → ZMod p.q)
    (v : Fin p.t → Fin p.n → ℤ) : ZMod p.q :=
  ∑ j : Fin p.t, ∑ l : Fin p.n, y j l * (v j l : ZMod p.q)

/-- Residual integer noise inner product `⟨e, v⟩ ∈ ℤ` after signal annihilation. -/
def kernelNoiseSum (p : DecomposedLWE.Params)
    (e : Fin p.t → Fin p.n → ℤ)
    (v : Fin p.t → Fin p.n → ℤ) : ℤ :=
  ∑ j : Fin p.t, ∑ l : Fin p.n, e j l * v j l

end AdvancedEncryption.WE.VandermondeDLWE.Audit
