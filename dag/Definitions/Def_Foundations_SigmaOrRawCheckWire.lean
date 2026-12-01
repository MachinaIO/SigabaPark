import Definitions.Def_Foundations_SigmaOrRawIndex
import Definitions.Def_Foundations_SigmaOrRawAnswerGate

namespace Foundations.SigmaOrRawCheckWire
open SigabaNeo SigabaNeo.Tape.Prog Cslib MerkleBounds ShamirRoot SigmaActiveFiveGame IDHostCircuit
open SigmaOrRawIndex (Args domain state bank request dropPhase)
abbrev W := List Bool
noncomputable def query := (root domain).atField 1
theorem bound {I : Type} {z n : I → ℕ} (q : Poly z n) :
    Poly z (fun i => (SigmaOrRawResponse.stage (n i)).bound) := by
  have h : Poly z (fun i => (SigmaOrRawResponse.ones (n i)).pcount) :=
    ((MerkleBounds.const 1).add ((MerkleBounds.const 5).mul q)).of_le (fun i => SigmaOrRawResponse.onesCount _)
  simp only [SigmaOrRawResponse.stage,SigmaOrRawResponse.code,pcount,ElGamalM.pcount_rdN,GGMHM.pcount_frmL,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
noncomputable def checked : Wire domain :=
  query.feed (fun i => SigmaOrRawResponse.stage (query.gate i).bound)
    (fun i x => SigmaOrRawResponse.checked (query.value i x))
    (fun i x => SigmaOrRawResponse.run _ _ (query.fits i x)) (bound query.cost)
end Foundations.SigmaOrRawCheckWire
