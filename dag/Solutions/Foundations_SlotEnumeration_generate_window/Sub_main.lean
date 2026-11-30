import Definitions.Def_Foundations_SlotEnumeration

open Foundations SigabaNeo

theorem solution (w c a : ℕ) (ha : a+c<2^w) :
    (SlotEnumeration.machine w c).run (SigabaNeo.Lattices.Algo.toBits w a) =
      PMF.pure ((SlotEnumeration.slots (a+c) (2*c+1)).flatMap (SigabaNeo.Lattices.Algo.toBits w)) ∧
    (∀ j, j ∈ SlotEnumeration.slots (a+c) (2*c+1) ↔ j ∈ ClockOTP.window a c) ∧
    (SlotEnumeration.machine w c).cost ≤ SlotEnumeration.bound w c := by
  exact ⟨(SlotEnumeration.run_machine w c a ha).trans (by rw [SlotEnumeration.encode]),
    SlotEnumeration.window a c, SlotEnumeration.cost w c⟩
