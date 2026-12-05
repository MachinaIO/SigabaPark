import Definitions.Def_Foundations_SealedTagBirthday
import CslibFrontier.Probability.Product

/-! Theorem 9.3, Game 1. The final IV is chosen after the entire transcript:
use the first matching encryption pad on a repeated IV, and an independent
uniform pad otherwise. Only repeated encryption IVs incur a birthday charge. -/
namespace Foundations.SealedTagFinalPad
open Cslib Probability.PMF RandomNonceCollision
variable {v k Q : ℕ}
abbrev X (v : ℕ) := BitString v
abbrev Y (k : ℕ) := BitString k
abbrev Table (v k : ℕ) := PRF.Funs v k

def mix (xs : Nonces v Q) (f g : Table v k) (z : X v) : Y k :=
  if ∃ i, xs i=z then f z else g z

theorem mixed (xs : Nonces v Q) :
    (uniformOfFintype (Table v k)).bind (fun f =>
      (uniformOfFintype (Table v k)).map (mix xs f)) = uniformOfFintype (Table v k) := by
  let swap (p : Table v k × Table v k) := (mix xs p.1 p.2,mix xs p.2 p.1)
  have invol : Function.Involutive swap := by
    rintro ⟨f,g⟩
    apply Prod.ext <;> funext z <;> by_cases h : ∃ i, xs i=z <;> simp [swap,mix,h]
  have hp := congrArg (PMF.map Prod.fst) (uniformOfFintype_map_equiv invol.toPerm)
  rw [PMF.map_comp,uniformOfFintype_prod_map_fst] at hp
  rw [uniformOfFintype_bind_map]
  exact hp

noncomputable def finish {α : Type} (xs : Nonces v Q) (ys : Keys k Q)
    (reply : α → Y k → PMF Bool) (z : X v × α) : PMF Bool :=
  if h : ∃ i, xs i=z.1 then reply z.2 (ys (Fin.find _ h))
  else (uniformOfFintype (Y k)).bind (reply z.2)

theorem fixed {α : Type} (xs : Nonces v Q) (pick : Keys k Q → PMF (X v × α))
    (reply : α → Y k → PMF Bool) :
    (uniformOfFintype (Table v k)).bind (fun f =>
      (pick (f ∘ xs)).bind fun z => reply z.2 (f z.1)) =
    (scheduled v k Q xs).bind (fun ys => (pick ys).bind (finish xs ys reply)) := by
  conv_lhs => rw [← mixed (k:=k) xs]
  simp only [scheduled,PMF.bind_bind,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext f
  have hr (g : Table v k) : mix xs f g ∘ xs = f ∘ xs := by
    funext i
    simp [Function.comp_def,mix,show ∃ j, xs j=xs i from ⟨i,rfl⟩]
  change ((uniformOfFintype (Table v k)).bind (fun g => (pick (mix xs f g ∘ xs)).bind
      fun z => reply z.2 (mix xs f g z.1))) =
    (pick (f ∘ xs)).bind (finish xs (f ∘ xs) reply)
  simp only [hr]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext pair
  obtain ⟨z,a⟩ := pair
  by_cases h : ∃ i, xs i=z
  · simp [mix,finish,h,Function.comp_def,Fin.find_spec (p := fun i => xs i=z) h]
  · simp only [finish,dif_neg h,mix,if_neg h]
    have he : (uniformOfFintype (Table v k)).map (fun g => g z) = uniformOfFintype (Y k) := by
      rw [← pi_uniformOfFintype,pi_map_eval]
    rw [← he,PMF.bind_map]
    rfl

noncomputable def tableGame {α : Type} (v k Q : ℕ)
    (pick : Nonces v Q → Keys k Q → PMF (X v × α)) (reply : α → Y k → PMF Bool) :=
  (iid (uniformOfFintype (X v)) Q).bind fun xs => (uniformOfFintype (Table v k)).bind fun f =>
    (pick xs (f ∘ xs)).bind fun z => reply z.2 (f z.1)

noncomputable def independentGame {α : Type} (v k Q : ℕ)
    (pick : Nonces v Q → Keys k Q → PMF (X v × α)) (reply : α → Y k → PMF Bool) :=
  (joint v k Q true).bind fun s => (pick s.1 s.2).bind (finish s.1 s.2 reply)

theorem bound {α : Type} (v k Q : ℕ) (pick : Nonces v Q → Keys k Q → PMF (X v × α))
    (reply : α → Y k → PMF Bool) :
    |(tableGame v k Q pick reply true).toReal - (independentGame v k Q pick reply true).toReal| ≤
      (Q.choose 2 : ℝ)/2^v := by
  let test := fun s : Nonces v Q × Keys k Q => (pick s.1 s.2).bind (finish s.1 s.2 reply)
  have he : tableGame v k Q pick reply = (joint v k Q false).bind test := by
    simp only [tableGame,joint,ite_false,Bool.false_eq_true,PMF.bind_bind,PMF.bind_map,test]
    exact congrArg (PMF.bind _) (funext fun xs => fixed xs (pick xs) reply)
  rw [he]
  exact observe v k Q test

end Foundations.SealedTagFinalPad
