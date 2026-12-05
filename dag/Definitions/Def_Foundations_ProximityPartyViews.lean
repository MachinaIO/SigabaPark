import Definitions.Def_Foundations_ProximityComparison

/-! Local transcripts of the repeated comparison in Figure 4.17. The parties retain their
shared master key. Bob samples a fresh uniform field multiplier for every invocation. -/
namespace Foundations.ProximityPartyViews
open Cslib Probability.PMF ProximityComparison

abbrev Masks (P t : ℕ) := Fin t → ZMod P × ZMod P

/-- Counter, outgoing masked location, incoming reply, and equality decision. -/
def aliceView {K : Type} {P t : ℕ} (cnt : Fin t → ℕ) (derive : K → Masks P t)
    (a b : Fin t → ZMod P) (k : K) (r : Fin t → ZMod P) :=
  (k, fun i =>
    let c : Coins P := (r i, derive k i)
    (cnt i, a i + (derive k i).1, response (server (a i) (b i) c),
      decide (decoded (a i) (b i) c = 0)))

/-- Bob's master key, fresh private coins and every message he sends. -/
def bobView {K : Type} {P t : ℕ} (cnt : Fin t → ℕ) (derive : K → Masks P t)
    (b : Fin t → ZMod P) (k : K) (r : Fin t → ZMod P) :=
  (k, r, fun i => (cnt i, r i, r i * (b i + (derive k i).1) + (derive k i).2))

/-- Reparameterize a uniform multiplier so that both decoded values coincide. -/
private noncomputable def scale {P : ℕ} [Fact P.Prime] (a b d : ZMod P)
    (h : a = b ↔ a = d) : ZMod P ≃ ZMod P :=
  if he : a = b then Equiv.refl _
  else
    let u := (a-b)/(a-d)
    have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr he)
      (sub_ne_zero.mpr (fun hd => he (h.mpr hd)))
    { toFun := (· * u), invFun := (· / u),
      left_inv := fun x => mul_div_cancel_right₀ x hu,
      right_inv := fun x => div_mul_cancel₀ x hu }

private theorem scale_law {P : ℕ} [Fact P.Prime] (a b d r : ZMod P) (h : a = b ↔ a = d) :
    scale a b d h r * (a-d) = r*(a-b) := by
  unfold scale
  split
  next he => rw [← h.mp he, ← he]; simp
  next he =>
    change r*((a-b)/(a-d))*(a-d) = _
    rw [mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr (fun hd => he (h.mpr hd)))]

theorem key_visible {K : Type} (P t : ℕ) [Fact P.Prime] (keys : PMF K)
    (cnt : Fin t → ℕ) (derive : K → Masks P t) (a b d : Fin t → ZMod P)
    (h : ∀ i, a i = b i ↔ a i = d i) :
    (keys.bind fun k => (uniformOfFintype (Fin t → ZMod P)).map (aliceView cnt derive a b k)) =
    (keys.bind fun k => (uniformOfFintype (Fin t → ZMod P)).map (aliceView cnt derive a d k)) := by
  congr 1
  funext k
  let E := Equiv.piCongrRight (fun i => scale (a i) (b i) (d i) (h i))
  conv_rhs => rw [← uniformOfFintype_map_equiv E, PMF.map_comp]
  congr 1
  funext r
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  have hd := scale_law (a i) (b i) (d i) (r i) (h i)
  have hr (x : ZMod P) (c : Coins P) :
      response (server (a i) x c) = c.1*(a i-x)-c.2.2 := by
    have := decoded_eq (a i) x c
    unfold decoded at this
    exact eq_sub_of_add_eq this
  simp only [aliceView, Function.comp_apply, Equiv.piCongrRight_apply, E, Pi.map, hr, decoded_eq, hd]

end Foundations.ProximityPartyViews
