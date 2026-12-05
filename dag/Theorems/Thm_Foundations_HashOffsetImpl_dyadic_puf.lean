import Definitions.Def_Foundations_HashOffsetPUF

open Foundations Foundations.HashOffsetImpl SigabaNeo

theorem Foundations.HashOffsetImpl.dyadic_puf (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig)
    (h : UHF.EpsDUF (source k lens n ε) I) (he : 0 ≤ ε) :
    let p := target k n lens ε
    let J := impl k n lens ε I
    UHF.DigestWellFormed J (UHF.boundParamsWord p) (k+n) n lens ∧ UHF.EpsPUF p J ∧
    UHF.cost J ≤ costBound (limit k n (UHF.boundParamsWord p)
      (UHF.dufParamsWord (source k lens n ε)) lens (I.machine UHF.Alg.hash).time) (UHF.cost I) := by
  sorry
