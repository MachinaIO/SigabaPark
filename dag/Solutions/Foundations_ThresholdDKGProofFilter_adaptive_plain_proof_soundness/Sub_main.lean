import Definitions.Def_Foundations_ThresholdDKGProofFilter

open Foundations
open Foundations.ThresholdDKGProofFilter
open SigabaNeo RSAHashWires ThresholdDKGAdaptiveExecution
variable (R : SigmaProtocol.Relation) (a : NIProof.Params) (F : Impl NIProof.sig)
open Foundations.ThresholdDKGProofFilter

theorem solution {N : ℕ} {A S : Type} (y : Fin N → A → R.Y) (π : A → List Bool) (snd : NIProof.Sound R a F)
    (B : ℕ) (cheap : budget R a B < 2^a.secBits) (t r : ℕ) (env : Driver N A S) (s : State N A S) :
    execute t env (check R a F y π B) r s =
      execute t env (sound (check R a F y π B) (fun i v => R.InL (y i v))) r s := by
  apply Foundations.ThresholdDKGProofFilter.board (y:=y) (π:=π) (snd:=snd) (B:=B) (cheap:=cheap) (t:=t) (r:=r) (env:=env) (s:=s) <;> assumption
