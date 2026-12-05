import Definitions.Def_Foundations_ComposePairPrinter

open Foundations SigabaNeo Cslib Foundations.HashComposeMachineView Foundations.HashComposeMachineSwitch Foundations.ComposePairPrinter

theorem solution {M Y : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (p : UHF.Params) (I : Impl UHF.sig) (m : M ↪ List Bool) (valid : ∀ a, UHF.IsMsg p.msgLens (m a))
    (c : Codec M Y) (d : Codec (Relay.WordLe (I.machine UHF.Alg.hash).time) Y)
    (A : Machine 1) (x : W) (B L bits : ℕ) (enc : KeyedMachineCompose.Encoder c d (family p I m) A.time B)
    (sz : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (Relay.WordLe (I.machine UHF.Alg.hash).time → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype _))) :
    ∃ z : M × M, (HashPairBudget.printer p (m z.1) (m z.2)).cost ≤ HashPairBudget.budget p ∧
      |win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key p)) (family p I m) F) -
        win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
      Real.sqrt ((KeyedMachineCompose.budget enc L * A.cost : ℕ)/(2:ℝ)^bits) +
        (A.time.choose 2 : ℝ)*rate p I m z := by
  classical
  obtain ⟨z,_,best⟩ := Finset.univ.exists_max_image (rate p I m) Finset.univ_nonempty
  refine ⟨z,HashPairBudget.printer_cost p _ _ (valid _) (valid _),?_⟩
  apply KeyedMachineCompose.security _ _ c d A x B L bits enc sz F prf _ ENNReal.toReal_nonneg
  intro a b h
  rw [pair p I m valid a b h]
  exact best _ (Finset.mem_univ _)
