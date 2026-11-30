import Definitions.Def_Foundations_SafePrimeDigest
import CslibFrontier.Probability.PMF.Uniform

/-! # Exact parameter distribution for the safe-prime compression function -/
namespace Foundations.SafePrimeDigest
open Foundations.DLog Foundations.Schnorr Cslib Cslib.Probability
abbrev Generators (P : ZpParams) := {u : Squares P // u.val ≠ 1}
abbrev Bases (P : ZpParams) := {x : Reps P // 2 ≤ x.val.val}

theorem generator_iff (P : ZpParams) (hv : P.Valid) (u : Squares P) :
    orderOf u.val = P.q ↔ u.val ≠ 1 := by
  letI := fact_q hv
  constructor
  · rintro he h; rw [h,orderOf_one] at he
    exact hv.2.1.ne_one he.symm
  · exact orderOf_eq_prime u.property

def generatorEquiv (P : ZpParams) (hv : P.Valid) (safe : P.p=2*P.q+1) (odd : P.q%2=1) :
    Bases P ≃ Generators P := by
  letI := fact_p hv
  let e := squareEquiv P hv safe odd
  have hOne : 1 < P.p := hv.1.one_lt
  have eqv (x : Reps P) : 2 ≤ x.val.val ↔ (e x).val ≠ 1 := by
    change 2 ≤ x.val.val ↔ x.val^2 ≠ 1
    have one : (1 : ZMod P.p).val = 1 := ZMod.val_one'' (by omega)
    constructor
    · intro hx hit
      rcases sq_eq_one_iff.mp hit with h|h
      · rw [h,one] at hx; omega
      · have hn : (1:ZMod P.p) ≠ 0 := one_ne_zero
        have lim := x.property.2
        rw [h,ZMod.neg_val,if_neg hn,one] at lim
        have hq := hv.2.1.two_le
        omega
    · intro hn
      by_contra! hh
      have hx := x.property.1
      have eq : x.val = 1 := ZMod.val_injective _ (by rw [one]; omega)
      simp [eq] at hn
  exact e.subtypeEquiv eqv

theorem distribution (P : ZpParams) (hv : P.Valid) (safe : P.p=2*P.q+1) (odd : P.q%2=1)
    [Fintype (Bases P)] [Fintype (Reps P)] [Fintype (Generators P)] [Fintype (Squares P)]
    [Nonempty (Bases P)] [Nonempty (Reps P)] [Nonempty (Generators P)] [Nonempty (Squares P)] :
    let e := (generatorEquiv P hv safe odd).symm.prodCongr (squareEquiv P hv safe odd).symm
    (PMF.uniformOfFintype (Generators P × Squares P)).map e = PMF.uniformOfFintype (Bases P × Reps P) :=
  PMF.uniformOfFintype_map_equiv _
end Foundations.SafePrimeDigest
