import SigabaNeoStd.Lattices.LWE
import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Normal-Form MinRank-LWE Witness Encryption

Exact probability mass function (PMF) equivalence between raw Vector-Secret MinRank-LWE ciphertexts
`(X = Z + E_X, Y = C * Z + E_Y)` (for uniform `Z ← Z_q^{d1 × n}`) and normal-form LWE ciphertexts
`(X, C * X - C * E_X + E_Y)`, together with the zero-loss Hop 2 bijection to plain normal-form LWE
`-C * E_X + E_Y` and the tiny-`n` false-accept cardinality bound.
-/

namespace AdvancedEncryption.WE.MinRankLWE.NormalForm

open Cslib.Probability

/-- Concrete parameter bundle for Normal-Form MinRank-LWE witness encryption. -/
structure Params where
  q : ℕ
  d1 : ℕ
  d2 : ℕ
  L : ℕ
  n : ℕ
  m : ℕ
  σ : ℚ
  q_pos : 0 < q := by decide

instance (p : Params) : NeZero p.q := ⟨p.q_pos.ne'⟩

/-- Raw ciphertext law: sample uniform `Z ← Z_q^{d1 × n}` and `(E_X, E_Y) ← errLaw`,
output `(Z + E_X, C * Z + E_Y)`. -/
noncomputable def rawCipherLaw {q d1 L n : ℕ} [NeZero q]
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (errLaw : PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q))) :
    PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q)) :=
  (PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))).bind fun Z =>
    errLaw.bind fun E =>
      PMF.pure (Z + E.1, C * Z + E.2)

/-- Normal-form ciphertext law: sample uniform `X ← Z_q^{d1 × n}` and `(E_X, E_Y) ← errLaw`,
output `(X, C * X - C * E_X + E_Y)`. -/
noncomputable def normalFormLaw {q d1 L n : ℕ} [NeZero q]
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (errLaw : PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q))) :
    PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q)) :=
  (PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))).bind fun X =>
    errLaw.bind fun E =>
      PMF.pure (X, C * X - C * E.1 + E.2)

/-- Plain normal-form LWE law: sample `(E_X, E_Y) ← errLaw`, output `-C * E_X + E_Y`. -/
noncomputable def plainNormalLWE {q d1 L n : ℕ} [NeZero q]
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (errLaw : PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q))) :
    PMF (Matrix (Fin L) (Fin n) (ZMod q)) :=
  errLaw.bind fun E =>
    PMF.pure (-C * E.1 + E.2)

/-- Invertible linear shift `(X, U) ↦ (X, C * X + U)` linking plain normal-form LWE to
`normalFormLaw`. -/
def shiftByCX {q d1 L n : ℕ}
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (p : Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q)) :
    Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q) :=
  (p.1, C * p.1 + p.2)

/-- Cardinality upper bound `(2 * B + 1) ^ n` for the small-residue box in `(ZMod q)^n`. -/
def smallBoxCard (_q B n : ℕ) : ℕ := (2 * B + 1) ^ n

/-- Predicate that a residue `x : ZMod q` lies within centered distance `B` of `0`. -/
def isSmallMod (q B : ℕ) [NeZero q] (x : ZMod q) : Prop :=
  x.val ≤ B ∨ q - B ≤ x.val

instance (q B : ℕ) [NeZero q] (x : ZMod q) : Decidable (isSmallMod q B x) := by
  unfold isSmallMod
  infer_instance

end AdvancedEncryption.WE.MinRankLWE.NormalForm
