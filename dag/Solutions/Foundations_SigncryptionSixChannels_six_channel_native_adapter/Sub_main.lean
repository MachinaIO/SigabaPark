import Definitions.Def_Foundations_SigncryptionSixChannels

open Foundations Foundations.SigncryptionSixChannels SigabaNeo Cslib

theorem solution (k : Keys) (L E : ℕ) (A : Machine 6) {U : Type} (O : Fin 2 × (List Bool) → StateT U PMF (List Bool)) (x : (List Bool)) (u : U) :
    let c:=config k A.time L
    let T:=(SigncryptionSixRelay.machine c A).time
    (machine k L E A).runWith O x u=(A.runWith (SigncryptionSixRelay.joint c
      (SigncryptionCCATransport.oracle (SigncryptionSignedTransport.law k.sp k.sender.sid k.senderSK k.sender.rid k.sig T E) O))
      x ([],u)).map fun r=>(r.1,r.2.2) := by
  exact Foundations.SigncryptionSixChannels.adaptive k L E A O x u
