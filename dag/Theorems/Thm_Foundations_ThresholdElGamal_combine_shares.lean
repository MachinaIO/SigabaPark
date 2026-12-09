import Definitions.Def_Foundations_Impl_ThresholdElGamal

open Foundations.ThresholdElGamal

theorem Foundations.ThresholdElGamal.combine_shares {G : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]
    (v : G) (hv : v ^ q = 1) (J : Finset ℕ) (x : ℕ → ZMod q)
    (hx : Set.InjOn x J) (f : Polynomial (ZMod q)) (hf : f.degree < J.card) :
    combine J x (share v f x) = v ^ (f.eval 0).val := by
  sorry
