import Definitions.Def_Foundations_ThresholdDKGProofPipeline

open Foundations
open Foundations.ThresholdDKGProofPipeline
open SigabaNeo Turing GenericThresholdSig GenericThresholdSig.MapTape GenericThresholdDec.Wires
open SigabaNeo.Tape.Prog (encodeTuple_cons encodeTuple_nil)
variable (R : SigmaProtocol.Relation) (a : NIProof.Params) (F : Impl NIProof.sig)
open Foundations.ThresholdDKGProofPipeline

theorem solution (p : PKE.Params) (E : Impl PKE.sig) (n B J : ℕ) (plan finish : Machine)
    (agenda : List Key → PMF (List (R.X × R.Y)))
    (layout : ∀ ks∈(iid (PKE.keyGen p E) n).support, plan.run (KeyGenTape.encoded false ks)=
      (agenda ks).map (fun xs => encodeTuple (xs.map (packet R a))))
    (fit : ∀ ks∈(iid (PKE.keyGen p E) n).support,∀ xs∈(agenda ks).support,
      xs.length=J ∧ (encodeTuple (xs.map (packet R a))).length≤B)
    (input : Foundations.ThresholdDKGProofPipeline.Word) : (machine F p E n B J plan finish).run input =
      (iid (PKE.keyGen p E) n).bind fun ks => (agenda ks).bind fun xs =>
        (Threshold.seqPMF (xs.map fun z => receipt R a F z.1 z.2)).bind
          (fun vs => finish.run (encodeTuple vs)) := by
  apply Foundations.ThresholdDKGProofPipeline.pipeline (p:=p) (E:=E) (n:=n) (B:=B) (J:=J) (plan:=plan) (finish:=finish) (agenda:=agenda) (layout:=layout) (fit:=fit) (input:=input) <;> assumption
