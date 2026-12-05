import Definitions.Def_Foundations_SigncryptionXYMachine

open Foundations SigabaNeo Cslib ROM SigncryptionXYMachine

/-- Explicit polynomial cost for a compiled chosen-identity wrapper in the ROM. Both roles, malformed frames, the protected pair, and arbitrary peer keys are covered by the same bound. -/
theorem solution (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (enc : Bool) (Q : ℕ) :
    let D := GGMHM.KM*(12*Q+6+6*(8*(Q+1)+2)+((5*(8*Q+4)+9)*(Q+1)^4+1)+1000*(Q+1)+2)^2
    (wrapper p i enc Q).cost ≤ (limit i enc+29)*(2*(D+2)^2*D) := by
  exact SigncryptionXYMachine.cost p i enc Q
