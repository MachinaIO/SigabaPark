import Definitions.Def_Foundations_BezoutInverseMachine

open Foundations.BezoutInverseMachine SigabaNeo.Lattices.Algo

theorem solution (W : ℕ) :
    (machine W).Deterministic ∧ (machine W).cost ≤ bound W ∧
    ∀ f e : ℕ, f < 2^W → e < 2^W → 1 < e → f.Coprime e →
      ∃ t q : ℕ, t < 2^W ∧ q < 2^(2*W) ∧
        (machine W).run (toBits W f ++ toBits W e) = PMF.pure (toBits W t) ∧
        f*t = 1 + e*q ∧
        ∀ (G : Type) [CommGroup G] (w y : G), w^e = y^f → (w^t / y^q)^e = y := by
  refine ⟨SigabaNeo.Tape.XProg.deterministic_toMachineB (.prog (program W)) (cf W) _ _ _,
    cost W, ?_⟩
  intro f e hf he he1 hcop
  let word := coefficient W f e
  let t := val word
  let q := (t*f)/e
  obtain ⟨hl, hmod⟩ := (Foundations.RSATDF.InvModP.run_invProg W f e hf he he1).2 hcop
  change word.length = W at hl
  change t*f % e = 1 at hmod
  have ht : t < 2^W := by simpa [t,hl] using val_lt word
  have hq : q < 2^(2*W) := by
    have hp : t*f < 2^W * 2^W := Nat.mul_lt_mul_of_lt_of_le ht hf.le (by positivity)
    rw [two_mul, pow_add]
    exact (Nat.div_le_self ..).trans_lt hp
  have hrel : f*t = 1 + e*q := by
    have h := Nat.mod_add_div (t*f) e
    rw [hmod] at h
    exact (Nat.mul_comm f t).trans h.symm
  refine ⟨t,q,ht,hq,?_,hrel,?_⟩
  · rw [run_machine]
    apply congrArg PMF.pure
    change word = toBits W (val word)
    exact (toBits_val word).symm.trans (congrArg (fun l => toBits l (val word)) hl)
  · intro G _ w y hw
    rw [div_pow, ← pow_mul w, mul_comm t e, pow_mul, hw, ← pow_mul, hrel, pow_add, pow_one,
      ← pow_mul y, mul_comm q e, mul_div_cancel_right]
