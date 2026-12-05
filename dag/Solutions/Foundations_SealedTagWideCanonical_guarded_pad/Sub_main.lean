import Definitions.Def_Foundations_SealedTagWideCanonical

open Foundations
open SigabaNeo Cslib
open SealedTagWidePort (expanded packed slots counters)
open Foundations.SealedTagWideCanonical

theorem solution (v d L m : ℕ) (hl : L≤2^d) (iv : BitString v) (f : PRF.Funs (v+d) m) :
    expanded v d L m hl (SealedTagWideSecurity.guarded f) (PRF.funWord iv)=PRF.funWord (SealedTagCounterRows.wide v d L m hl f iv) := by
  exact SealedTagWideCanonical.pad v d L m hl iv f
