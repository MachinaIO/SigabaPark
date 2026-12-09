import Definitions.Def_Foundations_SigmaReplayClosedSplice

open SigabaNeo Foundations Foundations.SigmaReplayClosedSplice

theorem solution :
    ∃ C d : ℕ, ∀ i : Input, (trial i.h i.j i.n i.R).cost ≤ C*(size i+1)^d ∧
      ∀ (coins pre old post : List Bool), (job coins pre old post).length=i.j →
        coins.length ≤ i.n → pre.length ≤ i.n → old.length ≤ i.n → post.length ≤ i.n → i.h ≤ i.n →
        (trial i.h i.j i.n i.R).run (job coins pre old post)=
          (uniformWord i.h).bind fun fresh => i.R.run (args coins pre old post fresh) := by
  obtain ⟨C,d,h⟩ := uniform
  exact ⟨C,d,fun i => ⟨h i,run _ _ _ _⟩⟩
