import Definitions.Def_Foundations_OAEPGuardedSearch

namespace Foundations.OAEPGuardedSearch
open ROM OAEPTranscriptInverse


theorem _root_.solution (h z : ℕ) (d : Word) (F I H W : Word → Word)
    (inv : ∀ x,(OAEPData.split h z x).isSome=true → I (F x)=x)
    (seeds rights : List Word) (y : Word) :
    decryptPublic h z d F H W seeds rights y=checked h z d F I H W seeds rights y := by
  exact exact_search h z d F I H W inv seeds rights y

end Foundations.OAEPGuardedSearch
