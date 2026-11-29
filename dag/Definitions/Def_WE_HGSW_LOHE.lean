import Mathlib

namespace AdvancedEncryption.WE.HGSWLOHE

/-- Concrete parameter bundle for Module Half-GSW (HGSW / LUNA-style gadget LOHE). -/
structure Params where
  q : ℕ
  N : ℕ
  m : ℕ
  L : ℕ
  Be : ℕ

/-- Power-of-two gadget vector `g_k = 2^k (mod q)` of length `L`. -/
def gadgetVec (q L : ℕ) : Fin L → ZMod q :=
  fun k => ((2 ^ k.val : ℕ) : ZMod q)

/-- Signed ternary bit-decomposition predicate `w = ∑_k bits_k · 2^k (mod q)` with `|bits_k| ≤ 1`. -/
def isBitDecomp {q L : ℕ} (w : ZMod q) (bits : Fin L → ℤ) : Prop :=
  (∀ k : Fin L, (bits k).natAbs ≤ 1) ∧
    ∑ k : Fin L, (bits k : ZMod q) * gadgetVec q L k = w

/-- Half-GSW encryption of `x ∈ ZMod q`: `b_k = (A s)_k + e_k + x · 2^k (mod q)`. -/
def hgswEnc {q m L : ℕ} (A : Matrix (Fin L) (Fin m) (ZMod q)) (s : Fin m → ZMod q)
    (e : Fin L → ℤ) (x : ZMod q) : Fin L → ZMod q :=
  fun k => (A.mulVec s) k + (e k : ZMod q) + x * gadgetVec q L k

/-- Gadget scalar evaluation `⟨bits, b⟩ (mod q)`. -/
def hgswScalarEval {q L : ℕ} (bits : Fin L → ℤ) (b : Fin L → ZMod q) : ZMod q :=
  ∑ k : Fin L, (bits k : ZMod q) * b k

/-- Integer noise evaluation `⟨bits, e⟩ ∈ ℤ`. -/
def hgswNoiseEval {L : ℕ} (bits : Fin L → ℤ) (e : Fin L → ℤ) : ℤ :=
  ∑ k : Fin L, bits k * e k

end AdvancedEncryption.WE.HGSWLOHE
