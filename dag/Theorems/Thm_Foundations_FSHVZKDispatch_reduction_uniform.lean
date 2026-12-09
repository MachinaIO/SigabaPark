import Definitions.Def_Foundations_FSHVZKDispatch

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational
open FSAdaptiveHybrid FSOneShotTest FSPhaseDispatch
open scoped ENNReal
open Foundations.FSHVZKDispatch

theorem Foundations.FSHVZKDispatch.reduction_uniform (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (b : Bool) (k : ℕ) (A : Machine 2) (w : Word) :
    game R p I h b k A w=uniformTest R p I h A w k b := by sorry
