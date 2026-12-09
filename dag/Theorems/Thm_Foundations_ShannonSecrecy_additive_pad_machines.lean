import Definitions.Def_Foundations_AdditivePad_Machines

open SigabaNeo Foundations Foundations.AdditivePad Cslib

theorem Foundations.ShannonSecrecy.additive_pad_machines  : ∃ K : ℕ, ∀ (n : ℕ) [NeZero n], ∃ E D : Machine,
    E.cost + D.cost ≤ K*(width n+1)^4 ∧
    (∀ k m : ZMod n, E.run (word n k.val ++ word n m.val) = PMF.pure (word n (k+m).val) ∧
      D.run (word n k.val ++ word n (k+m).val) = PMF.pure (word n m.val)) ∧
    ShannonSecrecy.Perfect (fun m : ZMod n => (Probability.PMF.uniformOfFintype (ZMod n)).bind
      fun k => E.run (word n k.val ++ word n m.val)) := by sorry
