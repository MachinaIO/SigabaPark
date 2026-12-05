import Definitions.Def_Foundations_SlotEnumeration

open Foundations SigabaNeo

theorem Foundations.SlotEnumeration.generate_window (w c a : ℕ) (ha : a+c<2^w) :
    (SlotEnumeration.machine w c).run (SigabaNeo.Lattices.Algo.toBits w a) =
      PMF.pure ((SlotEnumeration.slots (a+c) (2*c+1)).flatMap (SigabaNeo.Lattices.Algo.toBits w)) ∧
    (∀ j, j ∈ SlotEnumeration.slots (a+c) (2*c+1) ↔ j ∈ ClockOTP.window a c) ∧
    (SlotEnumeration.machine w c).cost ≤ SlotEnumeration.bound w c := by
  sorry
