import Definitions.Def_Foundations_OAEPGuardedChallengePairs

namespace Foundations.OAEPGuardedChallengePairs
open ROM OAEPTranscriptInverse OAEPGuardedSearch


theorem _root_.solution (h z : ℕ) (H F : Word → Word) (seeds rights : List Word)
    (issued : List (Word × Word)) (y x : Word)
    (found : x∈candidates h z (seeds++issued.map Prod.fst) (rights++issued.map Prod.snd) H)
    (image : F x=y) (fresh : y∉images h z H F issued) :
    ∃ r v,r.length=h ∧ v.length=z ∧ candidate h z H r v=x ∧
      ((r∈seeds ∧ v∈rights) ∨ (r∈seeds ∧ ∃ c∈issued,c.2=v) ∨
       (v∈rights ∧ ∃ c∈issued,c.1=r) ∨ ∃ a∈issued,∃ b∈issued,a≠b ∧ a.1=r ∧ b.2=v) := by
  exact partition h z H F seeds rights issued y x found image fresh

end Foundations.OAEPGuardedChallengePairs
