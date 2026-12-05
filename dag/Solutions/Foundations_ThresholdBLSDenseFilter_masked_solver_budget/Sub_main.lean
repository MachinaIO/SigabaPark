import Definitions.Def_Foundations_ThresholdBLSDenseFilter

open Foundations Foundations.ThresholdBLSDenseFilter
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ShamirRoot RSAHashWires RSAHashStages PrimeShamirTapeSchemes
open ThresholdBLSGroupedKernel ThresholdBLSShapePacket ThresholdBLSRectangularKernel
open ThresholdBLSSelection ThresholdSpanTape
variable {q D R d n : ℕ} [Fact q.Prime]

theorem solution {ι : Type} {z : ι → ℕ} (q D R : ι → ℕ) [∀ i,Fact (q i).Prime]
    (hq : MerkleBounds.Poly z (fun i => (q i).size)) (hd : MerkleBounds.Poly z D) (hr : MerkleBounds.Poly z R) :
    MerkleBounds.Poly z (fun i => (ThresholdBLSDenseFilter.machine (q i) (D i) (R i)).cost) := by
  exact Foundations.ThresholdBLSDenseFilter.budget q D R hq hd hr
