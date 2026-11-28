import Definitions.Def_WE_CircuitSAT
import Mathlib

/-!
# Zero-field Ising Max-Cut compilation of raw NAND circuits

For any registered raw NAND circuit `φ : Circuit n s` (`0 < s`), this file defines the
unit-weight zero-field Ising multigraph cut `isingCut φ hs σ` on `n + 2 + s` vertices:
- vertex `0` (`vFalse`): gauge false vertex `F`;
- vertex `1` (`vTrue`): gauge true vertex `T` (constant wire `0`);
- vertices `2 .. n + 1` (`vInput i`): input wires `1 .. n`;
- vertices `n + 2 .. n + 1 + s` (`vGate j`): gate output wires `n + 1 .. n + s`, with
  `vOut hs = n + 1 + s` the output of the last gate `s - 1`.

Forward references (wire index `w ≥ n + 1 + j` at gate `j`), which read `true` in
`SigabaNeo.evalGates`, map via `effWire` to `vTrue`. Each gate `j` contributes three unit-weight
NAE triangles `NAE(x, z, F)`, `NAE(y, z, F)`, `NAE(x, y, z)`, retaining parallel edges and
self-loops; two additional cut pins separate `F ≠ T` and `out ≠ F`.

The file also defines the standard Metric / Odd-Cycle LP relaxation (`IsMetricCut` and
`isingCutFrac`) over `ℚ`.
-/

namespace AdvancedEncryption.WE.IsingCut

open SigabaNeo AdvancedEncryption.WE.CircuitSAT Finset

/-- Number of cut edges in a unit-weight triangle `(a, b, c)` under Boolean spins `a, b, c`. -/
def triCutBool (a b c : Bool) : ℕ :=
  (if a != b then 1 else 0) + (if b != c then 1 else 0) + (if c != a then 1 else 0)

theorem triCutBool_le (a b c : Bool) : triCutBool a b c ≤ 2 := by
  cases a <;> cases b <;> cases c <;> decide

theorem triCutBool_not (a b c : Bool) : triCutBool (!a) (!b) (!c) = triCutBool a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Gauge false vertex `F = 0`. -/
def vFalse (n s : ℕ) : Fin (n + 2 + s) := ⟨0, by omega⟩

/-- Gauge true vertex `T = 1` (raw wire `0`). -/
def vTrue (n s : ℕ) : Fin (n + 2 + s) := ⟨1, by omega⟩

/-- Input vertex for input bit `i : Fin n` (raw wire `i + 1`). -/
def vInput {n s : ℕ} (i : Fin n) : Fin (n + 2 + s) := ⟨i.val + 2, by omega⟩

/-- Gate output vertex for gate `j : Fin s` (raw wire `n + 1 + j`). -/
def vGate {n s : ℕ} (j : Fin s) : Fin (n + 2 + s) := ⟨n + 2 + j.val, by omega⟩

/-- Circuit output vertex (last gate `s - 1`, raw wire `n + s`). -/
def vOut {n s : ℕ} (hs : 0 < s) : Fin (n + 2 + s) := ⟨n + 1 + s, by omega⟩

/-- Effective Ising vertex for raw wire `w` read by gate `j`.
Any forward reference (`w ≥ n + 1 + j`) reads `true` in `evalGates` and maps to `vTrue`. -/
def effWire {n s : ℕ} (j : Fin s) (w : Fin (n + 1 + s)) : Fin (n + 2 + s) :=
  if h : w.val < n + 1 + j.val then ⟨w.val + 1, by omega⟩ else vTrue n s

/-- Sum of the three NAE triangles for gate `j`: `NAE(x, z, F)`, `NAE(y, z, F)`, `NAE(x, y, z)`. -/
def gateCut {n s : ℕ} (φ : Circuit n s) (σ : Fin (n + 2 + s) → Bool) (j : Fin s) : ℕ :=
  let a := σ (effWire j (φ j).1)
  let b := σ (effWire j (φ j).2)
  let z := σ (vGate j)
  let f := σ (vFalse n s)
  triCutBool a z f + triCutBool b z f + triCutBool a b z

theorem gateCut_le {n s : ℕ} (φ : Circuit n s) (σ : Fin (n + 2 + s) → Bool) (j : Fin s) :
    gateCut φ σ j ≤ 6 := by
  simp only [gateCut]
  have h1 := triCutBool_le (σ (effWire j (φ j).1)) (σ (vGate j)) (σ (vFalse n s))
  have h2 := triCutBool_le (σ (effWire j (φ j).2)) (σ (vGate j)) (σ (vFalse n s))
  have h3 := triCutBool_le (σ (effWire j (φ j).1)) (σ (effWire j (φ j).2)) (σ (vGate j))
  omega

/-- Zero-field Ising cut weight of spin assignment `σ` on circuit `φ` (`0 < s`). -/
def isingCut {n s : ℕ} (φ : Circuit n s) (hs : 0 < s) (σ : Fin (n + 2 + s) → Bool) : ℕ :=
  (if σ (vFalse n s) != σ (vTrue n s) then 1 else 0) +
  (if σ (vOut hs) != σ (vFalse n s) then 1 else 0) +
  ∑ j : Fin s, gateCut φ σ j

theorem isingCut_le {n s : ℕ} (φ : Circuit n s) (hs : 0 < s) (σ : Fin (n + 2 + s) → Bool) :
    isingCut φ hs σ ≤ 6 * s + 2 := by
  unfold isingCut
  have hsum : ∑ j : Fin s, gateCut φ σ j ≤ 6 * s := by
    calc ∑ j : Fin s, gateCut φ σ j
        ≤ ∑ _j : Fin s, 6 := Finset.sum_le_sum fun j _ => gateCut_le φ σ j
      _ = 6 * s := by simp [Finset.sum_const, Fintype.card_fin, mul_comm]
  have hp1 : (if σ (vFalse n s) != σ (vTrue n s) then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hp2 : (if σ (vOut hs) != σ (vFalse n s) then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

theorem isingCut_eq_max_iff {n s : ℕ} (φ : Circuit n s) (hs : 0 < s) (σ : Fin (n + 2 + s) → Bool) :
    isingCut φ hs σ = 6 * s + 2 ↔
      (σ (vFalse n s) != σ (vTrue n s)) = true ∧
      (σ (vOut hs) != σ (vFalse n s)) = true ∧
      ∀ j : Fin s, gateCut φ σ j = 6 := by
  constructor
  · intro hmax
    unfold isingCut at hmax
    have hsum : ∑ j : Fin s, gateCut φ σ j ≤ 6 * s := by
      calc ∑ j : Fin s, gateCut φ σ j
          ≤ ∑ _j : Fin s, 6 := Finset.sum_le_sum fun j _ => gateCut_le φ σ j
        _ = 6 * s := by simp [Finset.sum_const, Fintype.card_fin, mul_comm]
    have hp1 : (if σ (vFalse n s) != σ (vTrue n s) then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hp2 : (if σ (vOut hs) != σ (vFalse n s) then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : (if σ (vFalse n s) != σ (vTrue n s) then 1 else 0) = 1 := by omega
    have h2 : (if σ (vOut hs) != σ (vFalse n s) then 1 else 0) = 1 := by omega
    have h3 : ∑ j : Fin s, gateCut φ σ j = 6 * s := by omega
    refine ⟨by by_cases hc : (σ (vFalse n s) != σ (vTrue n s)) = true
               · exact hc
               · rw [if_neg hc] at h1; omega,
            by by_cases hc : (σ (vOut hs) != σ (vFalse n s)) = true
               · exact hc
               · rw [if_neg hc] at h2; omega, ?_⟩
    intro j
    by_contra hne
    have hlt : gateCut φ σ j < 6 := Nat.lt_of_le_of_ne (gateCut_le φ σ j) hne
    have hsum_lt : ∑ i : Fin s, gateCut φ σ i < ∑ _i : Fin s, 6 :=
      Finset.sum_lt_sum (fun i _ => gateCut_le φ σ i) ⟨j, Finset.mem_univ j, hlt⟩
    have hconst : ∑ _i : Fin s, 6 = 6 * s := by simp [Finset.sum_const, Fintype.card_fin, mul_comm]
    omega
  · rintro ⟨h1, h2, h3⟩
    unfold isingCut
    rw [if_pos h1, if_pos h2]
    have hsum : ∑ j : Fin s, gateCut φ σ j = 6 * s := by
      calc ∑ j : Fin s, gateCut φ σ j
          = ∑ _j : Fin s, 6 := Finset.sum_congr rfl fun j _ => h3 j
        _ = 6 * s := by simp [Finset.sum_const, Fintype.card_fin, mul_comm]
    omega

/-! ### Metric / Odd-Cycle LP Relaxation -/

/-- A fractional cut vector `y : V → V → ℚ` satisfying symmetry, zero diagonal, `[0, 1]` bounds,
and all triangle / odd-cycle inequalities of the Metric LP relaxation of Max-Cut. -/
def IsMetricCut {V : Type*} (y : V → V → ℚ) : Prop :=
  (∀ u, y u u = 0) ∧
  (∀ u v, y u v = y v u) ∧
  (∀ u v, 0 ≤ y u v ∧ y u v ≤ 1) ∧
  (∀ u v w, y u v + y v w + y w u ≤ 2) ∧
  (∀ u v w, y u v ≤ y v w + y w u)

/-- Fractional cut value of a unit-weight triangle `(a, b, c)`. -/
def triCutFrac {V : Type*} (y : V → V → ℚ) (a b c : V) : ℚ :=
  y a b + y b c + y c a

/-- Fractional cut value of the three NAE triangles of gate `j`. -/
def gateCutFrac {n s : ℕ} (φ : Circuit n s)
    (y : Fin (n + 2 + s) → Fin (n + 2 + s) → ℚ) (j : Fin s) : ℚ :=
  let a := effWire j (φ j).1
  let b := effWire j (φ j).2
  let z := vGate j
  let f := vFalse n s
  triCutFrac y a z f + triCutFrac y b z f + triCutFrac y a b z

/-- Fractional zero-field Ising cut objective for circuit `φ` (`0 < s`). -/
def isingCutFrac {n s : ℕ} (φ : Circuit n s) (hs : 0 < s)
    (y : Fin (n + 2 + s) → Fin (n + 2 + s) → ℚ) : ℚ :=
  y (vFalse n s) (vTrue n s) + y (vOut hs) (vFalse n s) +
  ∑ j : Fin s, gateCutFrac φ y j

end AdvancedEncryption.WE.IsingCut
