import Definitions.Def_DecomposedLWE

/-!
# Hidden-Power Vandermonde Decomposed LWE

A circuit-independent, falsifiable lattice decision assumption extending Abram–Malavolta–Roy's
**Decomposed LWE** (`Definitions.Def_DecomposedLWE`, CRYPTO 2025, ePrint 2025/339) with a uniform
hidden folding challenge `r ← Z_q` whose Vandermonde powers `r^i` scale the diagonal gadget terms:

    (A_i, B_j, sᵀ A_i B_j + r^i · sᵀ G · δ_{i,j} + e_{i,j}ᵀ)_{i,j ∈ [t]}
      ≈_c (A_i, B_j, u_{i,j}ᵀ)_{i,j ∈ [t]}

with `A_i ← Z_q^{k×m}`, `s ← Z_q^k`, `r ← Z_q`, and `u_{i,j} ← Z_q^n` uniform, and
`B_j ← D_σ^{m×n}` and `e_{i,j} ← D_σ̃^n` discrete Gaussian over the integers (`n = k · ⌈log₂ q⌉`,
`G = I_k ⊗ (1, 2, …, 2^{⌈log₂ q⌉ − 1})`).

**Motivation.** In folded witness encryption over Decomposed LWE, public folding challenges allow
an adversary to cancel or project constraint combinations before the secret is hidden (the
public-fold obstruction). Replacing the constant diagonal coefficient `1` with a hidden Vandermonde
power `r^i` preserves exact honest cancellation for any zero constraint vector (`∀ i, c_i = 0`),
while ensuring that any nonzero constraint vector `c ≠ 0` over prime `q` yields a nonzero
univariate polynomial `∑ i, c_i X^i` of degree at most `t - 1`, which vanishes for at most `t - 1`
choices of `r ∈ Z_q`. Setting `r = 1` recovers `DecomposedLWE.realLaw` identically.

**Conjectured strength.** The security function `DecomposedLWE.H` is inherited directly from
`Definitions.Def_DecomposedLWE` as an explicit **conjecture**, open to independent Cryptanalysis AI
review (`tests_assumption`). In particular, the shared `B_j` matrices and the Vandermonde relation
`r^i` across diagonal blocks introduce algebraic structure that has no known reduction from plain
LWE.
-/

namespace AdvancedEncryption.WE.Assumptions.VandermondeDLWE

open SigabaNeo SigabaNeo.Lattices Cslib.Probability
open AdvancedEncryption.WE.Assumptions

/-- The Hidden-Power Vandermonde Decomposed LWE real law for a fixed folding challenge `r ∈ Z_q`:
`y_{i,j,l} = (∑ a, ∑ u, s a * A i a u * (B j u l : ZMod p.q)) +
  (if i = j then r ^ i.val * (∑ a, s a * DecomposedLWE.gadget p a l) else 0) +
  (e (i, j, l) : ZMod p.q)`. -/
noncomputable def realLawAt (p : DecomposedLWE.Params) (r : ZMod p.q) : PMF (List Bool) :=
  DecomposedLWE.lawWith p fun A B => do
    let s ← PMF.uniformOfFintype (Fin p.k → ZMod p.q)
    let e ← sampleFun (ι := Fin p.t × Fin p.t × Fin p.n) (DecomposedLWE.gauss p.σt)
    return fun i j l =>
      (∑ a, ∑ u, s a * A i a u * (B j u l : ZMod p.q)) +
        (if i = j then r ^ i.val * (∑ a, s a * DecomposedLWE.gadget p a l) else 0) +
        (e (i, j, l) : ZMod p.q)

/-- The Hidden-Power Vandermonde Decomposed LWE real law: sample a uniform hidden folding challenge
`r ← Z_q` and emit `realLawAt p r`. -/
noncomputable def realLaw (p : DecomposedLWE.Params) : PMF (List Bool) := do
  let r ← PMF.uniformOfFintype (ZMod p.q)
  realLawAt p r

/-- **Hidden-Power Vandermonde Decomposed LWE**, as a circuit-independent falsifiable assumption
with conjectured strength `DecomposedLWE.H p` bits (open to Cryptanalysis AI review). -/
noncomputable def decision : Assumption where
  Params := DecomposedLWE.Params
  problem p := Problem.decision (realLaw p) (DecomposedLWE.idealLaw p)
  H := DecomposedLWE.H

/-- Concrete parameter point targeting `WE_CircuitSAT_Capped` (128 inputs, `2^12 = 4096` NAND
gates, `t = 4226 = 128 + 4096 + 2` slots, prime modulus `q = 2^255 - 19`, `k = 4096`, `logq = 255`,
`m = 2 * k * logq = 2088960`, `σ = 8192`, `σt = 2^128 * 8192 = 2^141`). -/
def weCappedParams : DecomposedLWE.Params where
  k := 4096
  m := 2088960
  q := 2 ^ 255 - 19
  t := 4226
  σ := 8192
  σt := 2 ^ 128 * 8192
  q_pos := Nat.sub_pos_of_lt
    (Nat.lt_of_lt_of_le (by decide : 19 < 2 ^ 5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 255)))

/-- The weighted Vandermonde gadget sum
`∑ i : Fin p.t, c i * (r ^ i.val * (∑ a, s a * G_{a,l}))`
arising from a `c`-weighted linear combination of the diagonal blocks `y_{i,i,l}`. -/
def weightedDiagonalSum (p : DecomposedLWE.Params) (r : ZMod p.q)
    (s : Fin p.k → ZMod p.q) (c : Fin p.t → ZMod p.q) (l : Fin p.n) : ZMod p.q :=
  ∑ i : Fin p.t, c i * (r ^ i.val * (∑ a : Fin p.k, s a * DecomposedLWE.gadget p a l))

end AdvancedEncryption.WE.Assumptions.VandermondeDLWE
