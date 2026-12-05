import Definitions.Def_Foundations_DHROMDerivationMachine

open Foundations SigabaNeo Cslib ROM DLog DHROMDerivationMachine

/-- Single-machine forward-secure DH key derivation in the ROM. The tapes compute both DH powers and send the ordered seven-field coordinate to the shared private oracle with zero statistical loss. -/
theorem solution (h : ROM.Params) (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ)
    (sk pk a b u v pub S R : Word) (hp : (KeyExchange.paramsWord p).length≤B) (hsk : sk.length≤B) (hpk : pk.length≤B)
    (ctx : (encodeTuple [a,b,pub,u,v,S,R]).length≤B) (s : State) (good : ROMHashImpl.Sized h s) :
    (forwardCall h P p t B).runWith (fun q => ROM.hash h false q.2)
      (encodeTuple [sk,pk,encodeTuple [a,b,pub,u,v,S,R]]) s =
      (DHSigncryptionDerive.power P p t sk pk).bind fun w => (DHSigncryptionDerive.power P p t a b).bind fun z =>
        ROM.hash h false (DHSigncryptionROM.coordinate (some (pub,z)) u v w S R) s := by
  exact DHROMDerivationMachine.forwardRun h P p t B sk pk a b u v pub S R hp hsk hpk ctx s good
