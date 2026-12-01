import Definitions.Def_Foundations_FDHPlantedInverter

open Foundations FDHPlantedInverter
open SigabaNeo Cslib ROM FDHNativeRelay FDHROM

/-- A closed selective-target FDH inverter processes the actual TDF challenge image and extracts the candidate signature with the law of the planted ROM experiment. -/
theorem solution (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (pk m input : Word)
    (A : Machine 2) (V : ℕ) (t : TDF.Instance) (f : Word → Word)
    (law : ∀ a,a.length≤h.outLen → f a∈(TDF.eval p i pk a).support)
    (hm : m.length≤h.maxInput) (hy : t.y.length=h.outLen) (room : (TDF.view p t).length≤V) :
    (inverter h p i pk m input A V).run (TDF.view p t) =
      (A.runWith (simulated h f m) input (FDHChallengeCache.seed m t.y)).bind fun r =>
        (ROMKDF.SlotTape.machine A.time 1).run r.1 := by
  exact FDHPlantedInverter.inverts h p i pk m input A V t f law hm hy room
