import Definitions.Def_Foundations_ThresholdGSShareWireTape

open Foundations Foundations.ThresholdGSShareWireTape
open SigabaNeo Cslib ROM RSAHashStages RSAHashWires ShamirRoot
open ThresholdGSProgrammedShares ThresholdGSPrintedRelation ROMProofQueryGame ThresholdElGamalFull
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution (pw u v w π : Word) (n : ℕ) (hu : u.length=n) (hv : v.length=n) (hw : w.length=n) :
    (checker pw.length n π.length).M.run (encodeTuple [pw,u,v,w,π]) =
      PMF.pure (encodeTuple [pw,encodeTuple [v,u,w],π]) := by
  exact Foundations.ThresholdGSShareWireTape.check_packet pw u v w π n hu hv hw
