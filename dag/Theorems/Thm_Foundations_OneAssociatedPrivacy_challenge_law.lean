import Definitions.Def_Foundations_OneAssociatedPrivacy

open SigabaNeo Foundations Foundations.OneAssociatedGame

theorem Foundations.OneAssociatedPrivacy.challenge_law (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) :
    (game p E M b true A).map (fun z => (z.1,z.2.1)) =
      (keys p).bind fun k => A.runWith
        (OneAssociatedPrivacy.router p M k.2 (fun l r => Cipher.enc p.cipher E k.1 (if b then r else l)))
        (publicWord p) [] := by
  sorry
