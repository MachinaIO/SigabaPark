import Definitions.Def_Foundations_HORSTPathFinder

open Foundations Foundations.HORSTPathFinder Foundations.HORST Foundations.HORSTFrontierFinder

theorem solution {Y : Type} [DecidableEq Y] (h : Y × Y → Y) (d : ℕ) (ys : Index d → Y) (i : Index d) (y : Y) (ss : List Y) (ok : climb h d i y ss=some (tree h d ys)) (ne : y≠ys i) : wins h (find h d ys i y ss) := by
  exact Foundations.HORSTPathFinder.extracts h d ys i y ss ok ne
