import Definitions.Def_Foundations_AKETicketSchedule

open Foundations
open SigabaNeo Cslib Probability.PMF AKEPartner AKETicketCollision
open AKETicketSchedule

theorem solution {S : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (x : W) (A : Machine 7)
    (reader : W → W → Fin 7 × W → StateT S PMF W) (input : W) (s : S) :
    (uniformWord p.keyLen).bind (fun k => A.runWith (fun q v => (Cipher.enc p I k x).bind
      (fun c => reader k c q v)) input s) =
    (uniformWord p.keyLen).bind (fun k => (iid (Cipher.enc p I k x) A.time).bind (fun xs =>
      (ProbOracleComp.runWith (OracleComp.withSampleList [] (reader k))
        (A.machine.runOracle A.time input) (s,List.ofFn xs)).map (fun r => (r.1,r.2.1)))) := by
  exact AKETicketSchedule.presample p I x A reader input s
