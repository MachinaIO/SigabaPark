import Definitions.Def_Foundations_RSATDF_MachineLemmas

/-!
# Common words of the RSA trapdoor machines

Shared by the machine files of `Foundations.RSATDF.machines_of_progs`:

* `natWord_eq_toBits`: the fixed-width words of `Def_Foundations_RSA` (`natWord W v`, bit `i` is
  `v.testBit i`) are the little-endian words `toBits W v` of the tape programs.
* `skWord rp n d`: the secret key of the machines, `n` in `2ℓ` bits followed by `d` in
  `2ℓ + size e` bits (`dWidth`).
-/

namespace Foundations.RSATDF.MachCommon

open SigabaNeo SigabaNeo.Lattices.Algo Foundations RSA

theorem testBit_eq_toBits : ∀ (W v i : ℕ), i < W → (toBits W v)[i]? = some (v.testBit i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | W + 1, v, 0, _ => by
    simp [toBits, Nat.testBit_zero]
  | W + 1, v, i + 1, h => by
    rw [toBits, List.getElem?_cons_succ, testBit_eq_toBits W (v / 2) i (by omega),
      Nat.testBit_div_two]

/-- **`natWord` is `toBits`.** -/
theorem natWord_eq_toBits (W v : ℕ) : natWord W v = toBits W v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < W
  · rw [testBit_eq_toBits W v i hi]
    simp [natWord, hi]
  · rw [List.getElem?_eq_none (by simp [natWord]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- The width of the decryption exponent `d` in the secret key: `2ℓ + size e`. -/
def dWidth (rp : RSA.Params) : ℕ := 2 * rp.primeBits + rp.e.size

/-- The secret key: `n` in `2ℓ` bits, then `d` in `dWidth` bits. -/
def skWord (rp : RSA.Params) (n d : ℕ) : List Bool :=
  natWord (2 * rp.primeBits) n ++ natWord (dWidth rp) d

end Foundations.RSATDF.MachCommon
