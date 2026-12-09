import Definitions.Def_Foundations_ReceiverDHReduction

open Foundations SigabaNeo DLog DHSigncryptionROM ReceiverDHReduction

/-- The interactive DH assumption for the static ROM signcryption reduction implies the receiver-only assumption at a loss of three bits. The machine preserves the clock and its description-inclusive cost grows by at most five. -/
theorem solution (G : GroupDesc) (bits : ℕ) (h : I2CDH G (bits+3)) : ICDH G bits := by
  intro A
  have eq : challenge G (fun a b j => if j=0 then a else b) (machine A) =
      challenge G (fun _ b _ => b) A := by
    unfold challenge
    simp only [machine_law,Fin.succ_ne_zero,ite_false]
  have hb := h (machine A)
  rw [eq] at hb
  have hc : ((machine A).cost : ℝ) ≤ 5*(A.cost:ℝ) := by exact_mod_cast cost A
  unfold WinBits at hb ⊢
  rw [pow_add] at hb
  norm_num at hb
  linarith [Nat.cast_nonneg (α:=ℝ) A.cost]
