import Definitions.Def_Foundations_OrbitLocalChoices

open Foundations

open Foundations.OrbitLocalChoices

theorem Foundations.OrbitLocalChoices.translation_orbit  (q m : ℕ) [NeZero q] (small : m<q) (x : ZMod q) :
    (RandomMapDetector.run (fun z : ZMod q => z+1) x m).met=false := by
  sorry
