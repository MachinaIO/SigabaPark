import Definitions.Def_Foundations_SafePrimeDistribution

open Cslib Foundations Foundations.SafePrimeDigest Foundations.DLog Cslib.Probability

theorem Foundations.SafePrimeDigest.uniform_parameters  (P : ZpParams) (hv : P.Valid) (safe : P.p=2*P.q+1) (odd : P.q%2=1)
    [Fintype (Bases P)] [Fintype (Reps P)] [Fintype (Generators P)] [Fintype (Squares P)]
    [Nonempty (Bases P)] [Nonempty (Reps P)] [Nonempty (Generators P)] [Nonempty (Squares P)] :
    let e := (generatorEquiv P hv safe odd).symm.prodCongr (squareEquiv P hv safe odd).symm
    (PMF.uniformOfFintype (Generators P × Squares P)).map e = PMF.uniformOfFintype (Bases P × Reps P) := by sorry
