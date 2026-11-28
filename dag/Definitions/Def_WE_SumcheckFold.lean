import Mathlib
import Definitions.Def_WE_CircuitSAT

/-!
# Low-depth $\ell_2$-energy and univariate folding compilation for NAND Circuit-SAT

Compiles any registered `n`-input, `s`-gate NAND circuit `φ : Circuit n s`
(from `Definitions.Def_WE_CircuitSAT`, including forward references which read `true`
and unused input variables) into:
1. An exact integer $\ell_2$-norm ground-state energy `l2Energy φ hs w : ℤ` whose zeros
   correspond exactly to accepting traces of satisfying witnesses `x : Fin n → Bool`,
   with an exact integer gap `l2Energy φ hs w ≥ 1` on every non-accepting trace.
2. A modular constraint vector `modConstraints φ hs R w : Fin (1 + n + s + 1) → R` over
   any commutative ring `R`, together with its univariate random-linear fold `foldedEval`.
-/

namespace AdvancedEncryption.WE.SumcheckFold

open SigabaNeo AdvancedEncryption.WE.CircuitSAT

/-- Effective wire index read by gate `j`: any forward reference (`≥ n + 1 + j`)
resolves to wire `0` (the constant `true` wire). -/
def effWire {n s : ℕ} (j : Fin s) (idx : Fin (n + 1 + s)) : Fin (n + 1 + s) :=
  if idx.val < n + 1 + j.val then idx else ⟨0, by omega⟩

/-- Boolean-to-integer embedding (`false ↦ 0`, `true ↦ 1`). -/
def boolToInt (b : Bool) : ℤ :=
  if b then 1 else 0

/-- Full wire-value list produced by `SigabaNeo.evalGates` on `φ` and `x`. -/
def evalWireList {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) : List Bool :=
  (φ.gates.foldl estep (true :: List.ofFn x, true)).1

/-- Canonical `{0, 1}`-valued integer trace of `φ` on input assignment `x`. -/
def evalTrace {n s : ℕ} (φ : Circuit n s) (x : Fin n → Bool) (i : Fin (n + 1 + s)) : ℤ :=
  boolToInt ((evalWireList φ x).getD i.val true)

/-- Exact integer $\ell_2$-norm ground-state energy of a trace `w` for a NAND circuit `φ`
with `0 < s` gates:
- Wire `0` pinned to `1`: `(w 0 - 1)^2`
- Input wires `1..n` boolean: `∑ i, (w (i+1) * (w (i+1) - 1))^2`
- Gate `j` NAND equation: `∑ j, (w (n+1+j) + w (eff1 j) * w (eff2 j) - 1)^2`
- Output wire `n + s` pinned to `1`: `(w (n + s) - 1)^2`. -/
def l2Energy {n s : ℕ} (φ : Circuit n s) (_hs : 0 < s) (w : Fin (n + 1 + s) → ℤ) : ℤ :=
  (w ⟨0, by omega⟩ - 1) ^ 2
    + ∑ i : Fin n, (w ⟨i.val + 1, by have := i.isLt; omega⟩
        * (w ⟨i.val + 1, by have := i.isLt; omega⟩ - 1)) ^ 2
    + ∑ j : Fin s, (w ⟨n + 1 + j.val, by have := j.isLt; omega⟩
        + w (effWire j (φ j).1) * w (effWire j (φ j).2) - 1) ^ 2
    + (w ⟨n + s, by omega⟩ - 1) ^ 2

/-- The `M = 1 + n + s + 1` algebraic constraints of `φ` evaluated over any commutative ring `R`:
- index `0`: constant-one pin `w 0 - 1`
- indices `1..n`: input booleanity `w i * (w i - 1)`
- indices `1+n..n+s`: NAND gate `j` equation `w (n+1+j) + w (eff1 j) * w (eff2 j) - 1`
- index `1+n+s`: output pin `w (n + s) - 1`. -/
def modConstraints {n s : ℕ} (φ : Circuit n s) (_hs : 0 < s)
    (R : Type*) [CommRing R] (w : Fin (n + 1 + s) → R) :
    Fin (1 + n + s + 1) → R := fun k =>
  if _h0 : k.val = 0 then
    w ⟨0, by omega⟩ - 1
  else if _h1 : k.val < 1 + n then
    let wi := w ⟨k.val, by omega⟩
    wi * (wi - 1)
  else if _h2 : k.val < 1 + n + s then
    let j : Fin s := ⟨k.val - (1 + n), by omega⟩
    w ⟨n + 1 + j.val, by have := j.isLt; omega⟩
      + w (effWire j (φ j).1) * w (effWire j (φ j).2) - 1
  else
    w ⟨n + s, by omega⟩ - 1

/-- Univariate random-linear fold `∑ k, c k * r ^ k` of a constraint vector `c : Fin M → R`
at challenge `r : R`. -/
def foldedEval {M : ℕ} {R : Type*} [CommRing R] (c : Fin M → R) (r : R) : R :=
  ∑ k : Fin M, c k * r ^ k.val

end AdvancedEncryption.WE.SumcheckFold
