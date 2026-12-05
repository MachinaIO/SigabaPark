import Definitions.Def_Foundations_HashOffsetPUF

open Foundations Foundations.HashOffsetImpl SigabaNeo

theorem solution (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig)
    (h : UHF.EpsDUF (source k lens n ε) I) (he : 0 ≤ ε) :
    let p := target k n lens ε
    let J := impl k n lens ε I
    UHF.DigestWellFormed J (UHF.boundParamsWord p) (k+n) n lens ∧ UHF.EpsPUF p J ∧
    UHF.cost J ≤ costBound (limit k n (UHF.boundParamsWord p)
      (UHF.dufParamsWord (source k lens n ε)) lens (I.machine UHF.Alg.hash).time) (UHF.cost I) := by
  refine ⟨wellFormed k n lens ε I,?_,cost k n lens ε I⟩
  intro m hm f
  rw [exact_puf k n lens ε I ⟨m,hm⟩ f]
  exact HashOffsetGame.residue_bound _ I h he _ _
