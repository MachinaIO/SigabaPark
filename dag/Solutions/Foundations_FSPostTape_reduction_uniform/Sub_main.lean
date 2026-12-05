import Definitions.Def_Foundations_FSPostTape

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.FiatShamirROMProgramming Foundations.FSPostTape
open scoped ENNReal

theorem solution :
    ∃ C : ℕ, ∀ (n : ℕ) (y t c z : Word), y.length ≤ n → t.length ≤ n → c.length ≤ n → z.length ≤ n →
    (machine n).cost ≤ C*(n+1)^2 ∧
    (machine n).run (encodeTuple [y,encodeTuple [t,c,z]]) =
      PMF.pure (encodeTuple [encodeTuple [t,z],coordinate y t,c]) := by
  refine ⟨GGMHM.KM*3300^2,?_⟩
  intro n y t c z hy ht hc hz
  refine ⟨(FSPostTape.cost n).trans ?_,FSPostTape.law n y t c z hy ht hc hz⟩
  calc
    _ ≤ GGMHM.KM*(3300*(n+1))^2 := by gcongr; unfold room; omega
    _ = _ := by ring
