import Definitions.Def_Foundations_FSAdaptiveRelationInput

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FiatShamirROMProgramming FSAdaptiveHybrid
open Foundations.FSAdaptiveRelationInput

theorem solution  (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (early : Bool) (w : Word) (s : ROM.State) :
    ¬ ∃ K : Word → Word → PMF Bool, ∀ (L : Word → Prop),
      K (paramsWord (family L) p) (FSAdaptiveRelationInput.query w).2=(kernel (family L) p I h early (FSAdaptiveRelationInput.query w) s).map present := by
  apply FSAdaptiveRelationInput.obstruction <;> assumption
