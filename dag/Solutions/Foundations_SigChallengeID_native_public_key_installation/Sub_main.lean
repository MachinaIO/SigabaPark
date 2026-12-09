import Definitions.Def_Foundations_SigChallengeIDPublicGame

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive (History)
open SigChallengeIDSignatureJournalGame (verify)
open MultiTapeTM (frame)
open SigChallengeIDPublicGame

theorem solution (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (A : Machine 5)
    (vk sk : W) (hv : vk.length≤(J.machine Signature.Alg.keyGen).time) :
    (adversary p q J n A).runWith (Signature.signOracle q J none sk) (encodeTuple [Signature.paramsWord q,vk]) [] =
      (A.runWith (SigChallengeIDHostState.session (oracle p q J n vk sk) false n (J.machine Signature.Alg.sign).time)
        (encodeTuple [ID.paramsWord p,vk]) (SigChallengeIDHostState.initial vk,[])).map
        (fun r => (SigChallengeIDFirstWitnessTape.savedWord r.2.1.saved,r.2.2)) := by
  exact SigChallengeIDPublicGame.keyed p q J n A vk sk hv
