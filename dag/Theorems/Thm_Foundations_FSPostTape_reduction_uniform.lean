import Definitions.Def_Foundations_FSPostTape

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.FiatShamirROMProgramming Foundations.FSPostTape
open scoped ENNReal

theorem Foundations.FSPostTape.reduction_uniform :
    ∃ C : ℕ, ∀ (n : ℕ) (y t c z : Word), y.length ≤ n → t.length ≤ n → c.length ≤ n → z.length ≤ n →
    (machine n).cost ≤ C*(n+1)^2 ∧
    (machine n).run (encodeTuple [y,encodeTuple [t,c,z]]) =
      PMF.pure (encodeTuple [encodeTuple [t,z],coordinate y t,c]) := by sorry
