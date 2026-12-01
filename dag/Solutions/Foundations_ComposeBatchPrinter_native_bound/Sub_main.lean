import Definitions.Def_Foundations_ComposeBatchPrinter

open Foundations SigabaNeo Cslib Foundations.HashComposeMachineView Foundations.HashComposeMachineSwitch Foundations.ComposeBatchPrinter
open Foundations.ComposePairPrinter (Key family)

theorem solution {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (p : UHF.Params) (I : Impl UHF.sig) (m : M ↪ List Bool) (valid : ∀ a, UHF.IsMsg p.msgLens (m a))
    (c : Codec M Y) (d : Codec (Relay.WordLe (I.machine UHF.Alg.hash).time) Y)
    (A : Machine 1) (x : W) (B L bits : ℕ) (enc : KeyedMachineCompose.Encoder c d (family p I m) A.time B)
    (sz : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (Relay.WordLe (I.machine UHF.Alg.hash).time → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype _))) :
    ∃ S : Finset M, S.card ≤ A.time ∧
      (printer p (packet m S)).cost ≤ budget p (A.time*(2*p.msgLens.sup id+1)) ∧
      |win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key p)) (family p I m) F) -
        win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
      Real.sqrt ((KeyedMachineCompose.budget enc L * A.cost : ℕ)/(2:ℝ)^bits) + rate p I m S := by
  classical
  let sets := (Finset.univ : Finset (Finset M)).filter (fun S => S.card ≤ A.time)
  have ne : sets.Nonempty := ⟨∅,by simp [sets]⟩
  obtain ⟨S,mem,best⟩ := sets.exists_max_image (rate p I m) ne
  have cap := (Finset.mem_filter.mp mem).2
  refine ⟨S,cap,cost p _ ((packet_len p m valid S).trans (Nat.mul_le_mul_right _ cap)),?_⟩
  apply (abs_sub_le _ (win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key p)) (family p I m)
      (Probability.PMF.uniformOfFintype _))) _).trans
  apply add_le_add (KeyedMachineCompose.outer_gap _ _ c d A x B L bits enc sz F prf)
  apply switch_on_sets _ _ _ _ _ _ ENNReal.toReal_nonneg
  intro S' h
  rw [collision p I m valid S']
  exact best S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
