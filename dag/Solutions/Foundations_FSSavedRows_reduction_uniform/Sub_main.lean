import Definitions.Def_Foundations_FSSavedRows

open Foundations SigabaNeo Cslib
open Foundations.FSSavedRows Foundations.ROM Foundations.FSSavedRun Foundations.FSMultiReplay
open scoped ENNReal

theorem solution {Q σ α : Type} (O : Q → StateT σ PMF ROM.Word) (fresh : Q → σ → Bool) (install : Q → σ → ROM.Word → σ) (select : Q → σ → ROM.Word → α × σ → Option ROM.Word) (ℓ m : ℕ) (draw : ∀ q s, fresh q s=true →
    O q s = (uniformWord ℓ).map fun c => (c,install q s c))
    (P : Split.Prog Q Word α) (s : σ) (i : Fin m) :
    (paths O fresh select ℓ m P s).map (fun xs => xs i) =
    (pause O P s i.val).bind fun cut => (row ℓ (cont O fresh install select cut)).map (cut,·) := by
  exact FSSavedRows.marginal O fresh install select ℓ m draw P s i
