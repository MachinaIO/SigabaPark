import Definitions.Def_Foundations_FSNativeSnapshot

open Foundations SigabaNeo Cslib
open Foundations.FSNativeSnapshot Foundations.ROM Foundations.FSSavedRun
open scoped ENNReal

theorem solution {σ α : Type} {ops : ℕ} (A : Machine ops) (O : Query ops → StateT σ PMF Word)
    (finish : Word → Split.Prog (Query ops) Word α) (x : Word) (s : σ) (j : ℕ) :
    (save A.machine O finish A.time (A.machine.initialConfig x) s j).map (decode A.machine finish) =
    pause O (A.machine.runOracle A.time x >>= finish) s j := by
  exact FSNativeSnapshot.initial A O finish x s j
