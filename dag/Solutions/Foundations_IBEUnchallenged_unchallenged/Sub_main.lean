import Definitions.Def_Foundations_IBEUnchallenged

open Foundations Foundations.IBEUnchallenged
open SigabaNeo Cslib ROM IBEAdaptiveROM IBEClockedTape
variable (p : IBE.Params) (D : Domain p) (impl : SigabaNeo.Impl IBE.sig)

theorem solution (A : Machine 3) (w : Word) (t : S) (ht : ¬issued t) :
    IBEAdaptiveROM.experiment p D impl false A (w,t)=IBEAdaptiveROM.experiment p D impl true A (w,t) := by
  apply IBEUnchallenged.equal <;> assumption
