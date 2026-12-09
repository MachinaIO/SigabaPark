import Definitions.Def_Foundations_FSFinalPort

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem Foundations.FSFinalPort.reduction_uniform : ∃ K : ℕ, ∀ (h : ROM.Params) (A : Machine 1) (x : ROM.Word),
    (FSFinalPort.machine h A).cost ≤ (FSFinalPort.cap h A+29)*(K*(A.time+2)^2*A.cost) ∧
    (FSFinalPort.machine h A).runWith (FSFinalPort.service h A) x ROM.empty =
      (FiatShamirROMSound.execution h A x).map (fun r => (FSFinalPort.pack r.1,r.2)) := by sorry
