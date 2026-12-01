import Definitions.Def_Foundations_DHROMDerivationMachine

open Foundations SigabaNeo Cslib ROM DLog DHROMDerivationMachine

/-- Single-machine static DH key derivation in the ROM. The tapes compute the shared power from the submitted peer word, frame the ordered public fields and issue one private hash query with zero statistical loss. -/
theorem solution (h : ROM.Params) (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ) (sk pk u v S R : Word)
    (hp : (KeyExchange.paramsWord p).length≤B) (hsk : sk.length≤B) (hpk : pk.length≤B)
    (ctx : (encodeTuple [u,v,S,R]).length≤B) (s : State) (good : ROMHashImpl.Sized h s) :
    (staticCall h P p t B).runWith (fun q => ROM.hash h false q.2) (encodeTuple [sk,pk,encodeTuple [u,v,S,R]]) s =
      (DHSigncryptionDerive.power P p t sk pk).bind fun w => ROM.hash h false (DHSigncryptionROM.coordinate none u v w S R) s := by
  exact DHROMDerivationMachine.staticRun h P p t B sk pk u v S R hp hsk hpk ctx s good
