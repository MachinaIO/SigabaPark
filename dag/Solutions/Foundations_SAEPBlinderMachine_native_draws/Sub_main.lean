import Definitions.Def_Foundations_SAEPBlinderMachine

namespace Foundations.SAEPBlinderMachine
open SigabaNeo Cslib ROM SigabaNeo.Lattices.Algo SealedTagFreshMachine
open SAEPInstanceTransfer SAEPDyadicBlinders GGMHM GlueP ElGamalM


theorem _root_.solution (rp : RSA.Params) (p q b : ℕ)
    (key : (p,q)∈RSA.primePairs rp.primeBits rp.e) (P : Predictor) (y : ℕ) (input : Word)
    [NeZero (p*q)] :
    ((machine rp).run input).bind (fun packed =>
      let uv := read (p*q) packed
      round (p*q) rp.e ((p*q).size-1-b) (2*rp.primeBits) (P (p*q)) y uv.1 uv.2) =
      finiteRun rp b P (p*q) y := by
  exact finite_run rp p q b key P y input

end Foundations.SAEPBlinderMachine
