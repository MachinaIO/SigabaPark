import Definitions.Def_Foundations_EncodedPRF
import CslibFrontier.Probability.Product

/-! # Exact adaptive transcript masses before a hash collision (Theorem 7.7)
A full transcript fixes exactly the answers at its queried points. When a hash
is injective on those points, restriction of a uniform function to their images
has exactly the same distribution as restriction to the original points. -/
namespace Foundations.HashComposeTrace
open Cslib EncodedPRF
abbrev View (M Y : Type) := Bool × List (M × Y)

def record {M Y : Type} (f : M → Y) : Tree M Y → View M Y
  | .pure b => (b,[])
  | .liftBind x k => let v := record f (k (f x)); (v.1,(x,f x)::v.2)

theorem erases {M Y : Type} (f : M → Y) (a : Tree M Y) :
    ((record f a).1,(record f a).2.map Prod.fst) = transcript f a := by
  induction a with
  | pure => rfl
  | liftBind x k ih =>
    change (_,x :: _) = ((transcript f (k (f x))).1,x::(transcript f (k (f x))).2)
    rw [← ih (f x)]; rfl

theorem record_eq {M Y : Type} (f g : M → Y) (a : Tree M Y) :
    record g a = record f a ↔ ∀ m ∈ (record f a).2.map Prod.fst, g m=f m := by
  induction a with
  | pure => simp [record]
  | liftBind x k ih =>
    by_cases h : g x=f x
    · simp only [record,h,List.map_cons,List.mem_cons,forall_eq_or_imp,Prod.mk.injEq,
        List.cons.injEq,true_and]
      simpa only [← Prod.ext_iff] using (ih (f x))
    · simp [record,h]

theorem atom {M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (h : M → X) (a : Tree M Y) (z : View M Y)
    (hi : Set.InjOn h ((z.2.map Prod.fst).toFinset : Set M)) :
    ((Probability.PMF.uniformOfFintype (X → Y)).map fun g => record (g ∘ h) a) z =
      ((Probability.PMF.uniformOfFintype (M → Y)).map fun f => record f a) z := by
  classical
  by_cases hz : ∃ f, record f a=z
  · obtain ⟨f,rfl⟩ := hz
    let S := ((record f a).2.map Prod.fst).toFinset
    let embed : S ↪ X := ⟨fun u => h u.val,fun u v e => Subtype.ext (hi u.property v.property e)⟩
    let incl : S ↪ M := ⟨Subtype.val,Subtype.val_injective⟩
    let y : S → Y := fun u => f u.val
    have eq (D : Type) [Fintype D] [DecidableEq D] (c : M → D) (e : S ↪ D)
        (he : ∀ u : S, e u=c u.val) :
        ((Probability.PMF.uniformOfFintype (D → Y)).map fun g => record (g ∘ c) a) (record f a) =
        ((Probability.PMF.uniformOfFintype (D → Y)).map fun g => g ∘ e) y := by
      rw [PMF.map_apply,PMF.map_apply]
      apply tsum_congr
      intro g
      have iff : record f a = record (g ∘ c) a ↔ y = g ∘ e := by
        rw [eq_comm,record_eq]
        constructor
        · intro ok; funext u; exact (by simpa [y,Function.comp_def,he] using
            (ok u.val (List.mem_toFinset.mp u.property)).symm)
        · intro eq m hm
          let u : S := ⟨m,by simpa [S] using hm⟩
          simpa [y,u,Function.comp_def,he] using (congrFun eq u).symm
      by_cases ok : y = g ∘ e
      · simp [iff.mpr ok,ok]
      · have no : ¬ record f a = record (g ∘ c) a := fun hp => ok (iff.mp hp)
        simp [no,ok]
    have e₁ := eq X h embed (fun _ => rfl)
    have e₂ := eq M id incl (fun _ => rfl)
    have l₁ := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Y) embed
    have l₂ := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Y) incl
    exact e₁.trans ((congrArg (fun d : PMF (S → Y) => d y) (l₁.trans l₂.symm)).trans e₂.symm)
  · have all : ∀ f, record f a ≠ z := by simpa using hz
    have left (g : X → Y) : z ≠ record (g ∘ h) a := (all _).symm
    have right (f : M → Y) : z ≠ record f a := (all _).symm
    simp [PMF.map_apply,left,right]

end Foundations.HashComposeTrace
