import Definitions.Def_Foundations_HORSTFrontierFinder

open Foundations Foundations.HORSTFrontierFinder HORST HORSTFrontier
variable {Y : Type} [DecidableEq Y]

theorem Foundations.HORSTFrontierFinder.compact_collision_extraction (h : Y × Y → Y) : ∀ d (s : Sel d) (ys zs : Index d → Y)
    (a : Proof Y d s) (i : Index d), s i=true → zs i≠ys i →
    read h d s a zs=tree h d ys → wins h (find h d s ys zs a i) := by
  sorry
