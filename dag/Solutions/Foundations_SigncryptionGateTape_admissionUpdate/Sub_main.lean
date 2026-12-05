import Definitions.Def_Foundations_SigncryptionGateTape

open Foundations SigncryptionGateTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM ROM
open Foundations.SigncryptionGateTape

/-- The compiled gate updates its protected admission bit from the actual selection reply and restores the native query and reply tapes. -/
theorem solution (always live select : Bool) (q w : Word) (L : ℕ) :
    (post select).run (Function.update (ready always live q L) 20 w)=
      Inline.layout (m:=21) q w (flag (admit select live w)) := by
  exact SigncryptionGateTape.returned always live select q w L
