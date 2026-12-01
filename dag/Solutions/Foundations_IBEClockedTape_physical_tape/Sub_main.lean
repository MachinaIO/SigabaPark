import Definitions.Def_Foundations_IBEClockedTape

open Foundations Foundations.IBEClockedTape
open SigabaNeo Cslib ROM IBEAdaptiveROM
variable (p : IBE.Params) (D : Domain p) (impl : SigabaNeo.Impl IBE.sig)

theorem solution (b : Bool) (A : Machine 3) :
    (IBE.setup p impl).bind (fun keys => ((Probability.PMF.iid (uniformWord D.rom.outLen) A.time).map List.ofFn).bind
      (saved p D impl b keys A)) = IBEAdaptiveROM.experiment p D impl b A := by
  apply IBEClockedTape.experiment <;> assumption
