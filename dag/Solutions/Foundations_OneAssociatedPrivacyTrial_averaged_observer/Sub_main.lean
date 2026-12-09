import Definitions.Def_Foundations_OneAssociatedPrivacyTrial

open Foundations
open SigabaNeo Cslib Turing OneAssociatedGame OneAssociatedSemantic
open OneAssociatedPrivacyInline (host)
open Foundations.OneAssociatedPrivacyTrial

theorem solution (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (b : Bool) :
    (OneAssociatedCCA.privacy p E I b A).map Prod.fst =
      ((uniformWord p.mac.keyLen).bind fun k => Cipher.ssExp p.cipher E b (observer p E I k A)).map Prod.fst := by
  exact OneAssociatedPrivacyTrial.law p E I A b
