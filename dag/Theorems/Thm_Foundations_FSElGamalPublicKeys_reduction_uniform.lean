import Definitions.Def_Foundations_FSElGamalPublicKeys

open Foundations SigabaNeo Cslib
open Foundations.FSElGamalPublicKeys Foundations.ROM Foundations.FiatShamirROMParallelCCA Foundations.FSCCASaved Foundations.FSSavedRun
open scoped ENNReal

theorem Foundations.FSElGamalPublicKeys.reduction_uniform (P : DLog.ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (hlen : h.outLen=p.chalLen) (A : Machine 3) (n : ℕ) :
    FSElGamalSavedFork.experiment P p h pp I b A n=game P h pp I b A n := by sorry
