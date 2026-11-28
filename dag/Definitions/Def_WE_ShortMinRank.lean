import Definitions.Def_WE_CircuitSAT
import Mathlib

/-!
# Short-Witness Gap-MinRank over `ℤ` for NAND-Circuit SAT

Definitions for the short-witness binary outer-product MinRank formulation of NAND-circuit
satisfiability (`AdvancedEncryption.WE.CircuitSAT`), together with two naive ciphertext encodings
(radix-2 bit-decomposition gadget expansion and CRT-slot embedding) whose exact algebraic breaks
are proved in companion theorems.
-/

namespace AdvancedEncryption.WE.ShortMinRank

open SigabaNeo AdvancedEncryption.WE.CircuitSAT

/-- Parameter bundle for a Short-Witness Gap-MinRank witness encryption scheme over `ℤ` / `ZMod q`. -/
structure Params where
  q : ℕ
  d1 : ℕ
  d2 : ℕ
  L : ℕ
  n : ℕ
  m : ℕ
  B_a : ℕ
  B_u : ℕ

/-- The binary/integer outer-product matrix `w wᵀ` of a trace vector `w : Fin N → ℤ`. -/
def outerProd {N : ℕ} (w : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => w i * w j

/-- Wire index `0` (constant `true`) in `Fin (n + 1 + s)`. -/
def zeroIdx (n s : ℕ) : Fin (n + 1 + s) :=
  ⟨0, Nat.add_pos_left (Nat.succ_pos n) s⟩

/-- Output wire index `n + 1 + j` of gate `j : Fin s` in `Fin (n + 1 + s)`. -/
def gateIdx {n s : ℕ} (j : Fin s) : Fin (n + 1 + s) :=
  ⟨n + 1 + j.val, Nat.add_lt_add_left j.isLt (n + 1)⟩

/-- Final output wire index `n + s` (last gate when `0 < s`) in `Fin (n + 1 + s)`. -/
def outIdx (n s : ℕ) : Fin (n + 1 + s) :=
  ⟨n + s, Nat.add_lt_add_right (Nat.lt_succ_self n) s⟩

/-- Effective wire index read by gate `j`: forward references (`idx ≥ n + 1 + j`) read wire `0`
(`true`), matching `SigabaNeo.evalGates` / `estep`. -/
def effWire {n s : ℕ} (j : Fin s) (idx : Fin (n + 1 + s)) : Fin (n + 1 + s) :=
  if idx.val < n + 1 + j.val then idx else zeroIdx n s

/-- Effective first input wire of gate `j` in circuit `φ`. -/
def eff1 {n s : ℕ} (φ : Circuit n s) (j : Fin s) : Fin (n + 1 + s) :=
  effWire j (φ j).1

/-- Effective second input wire of gate `j` in circuit `φ`. -/
def eff2 {n s : ℕ} (φ : Circuit n s) (j : Fin s) : Fin (n + 1 + s) :=
  effWire j (φ j).2

/-- Linear NAND-trace constraints on an `(n + 1 + s) × (n + 1 + s)` integer matrix `W`:
constant wire `W 0 0 = 1`, Boolean idempotence `W i i = W 0 i`, row-0/col-0 symmetry
`W i 0 = W 0 i`, NAND gate equations `W (eff1 φ j) (eff2 φ j) + W 0 (n + 1 + j) = 1`,
and accepting output `W 0 (n + s) = 1`. -/
def ValidNandMatrix {n s : ℕ} (φ : Circuit n s) (_hs : 0 < s)
    (W : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℤ) : Prop :=
  W (zeroIdx n s) (zeroIdx n s) = 1 ∧
  (∀ i : Fin (n + 1 + s), W i i = W (zeroIdx n s) i) ∧
  (∀ i : Fin (n + 1 + s), W i (zeroIdx n s) = W (zeroIdx n s) i) ∧
  (∀ j : Fin s, W (eff1 φ j) (eff2 φ j) + W (zeroIdx n s) (gateIdx j) = 1) ∧
  W (zeroIdx n s) (outIdx n s) = 1

/-- Naive radix-2 gadget-expanded ciphertext matrix `Y_k = 2^k • (M_r * Z) + E_k` over `ZMod q`. -/
def gadgetEncY {q d1 d2 m : ℕ} (k : ℕ)
    (M_r : Matrix (Fin d1) (Fin d2) (ZMod q))
    (Z : Matrix (Fin d2) (Fin m) (ZMod q))
    (E_k : Matrix (Fin d1) (Fin m) (ZMod q)) :
    Matrix (Fin d1) (Fin m) (ZMod q) :=
  ((2 ^ k : ℕ) : ZMod q) • (M_r * Z) + E_k

/-- Naive CRT-slot ciphertext matrix `Y = Q • (M_r * Z) + E_Y` over `ZMod (p1 * Q)`. -/
def crtEncY {p1 Q d1 d2 m : ℕ}
    (M_r : Matrix (Fin d1) (Fin d2) (ZMod (p1 * Q)))
    (Z : Matrix (Fin d2) (Fin m) (ZMod (p1 * Q)))
    (E_Y : Matrix (Fin d1) (Fin m) (ZMod (p1 * Q))) :
    Matrix (Fin d1) (Fin m) (ZMod (p1 * Q)) :=
  (Q : ZMod (p1 * Q)) • (M_r * Z) + E_Y

end AdvancedEncryption.WE.ShortMinRank
