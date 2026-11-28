import Mathlib

namespace AdvancedEncryption.WE.GapMDCLWE

/-- Parameter tuple for a GapMDC-LWE / LPN witness-encryption instance. -/
structure Params where
  q : ℕ
  k : ℕ
  m : ℕ
  N : ℕ
  n : ℕ
  dY : ℕ
  dN : ℕ
  σ : ℚ

/-- Noisy code-based LWE ciphertext matrix `Y = H * Z + E (mod q)`. -/
def codeEncY {q m N n : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) ℤ) : Matrix (Fin N) (Fin n) (ZMod q) :=
  fun i l => (∑ j : Fin m, H i j * Z j l) + (E i l : ZMod q)

/-- `w ∈ ℤ^N` is a dual codeword of `H` over `ZMod q` when `wᵀ H = 0 (mod q)`. -/
def IsDualCodeword {q m N : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q)) (w : Fin N → ℤ) : Prop :=
  ∀ j : Fin m, ∑ i : Fin N, (w i : ZMod q) * H i j = 0

/-- Hamming weight of an integer vector `w : Fin N → ℤ`. -/
def hammingWt {N : ℕ} (w : Fin N → ℤ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => w i ≠ 0)).card

/-- Dual linear test `(wᵀ Y)_l = ∑_i w_i Y_{i,l}` in `ZMod q`. -/
def dualTest {q N n : ℕ}
    (w : Fin N → ℤ) (Y : Matrix (Fin N) (Fin n) (ZMod q)) (l : Fin n) : ZMod q :=
  ∑ i : Fin N, (w i : ZMod q) * Y i l

end AdvancedEncryption.WE.GapMDCLWE
