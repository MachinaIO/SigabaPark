import Definitions.Def_Foundations_AKETicketCollision

open Foundations
open SigabaNeo Cslib AKEPartner
open AKETicketCollision

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig) (x y : W)
    (correct : Cipher.Correct p I) (secure : CPACipher.CPASecure p I)
    (hx : Cipher.IsMsg p x) (hy : Cipher.IsMsg p y) (len : x.length=y.length) (diff : x≠y) :
    (2:ℝ)^p.secBits*(prob (pairs p I x x) (fun z => z.1=z.2))^2 ≤
      (HashExtensionProbe.budget (4*x.length+2) (I.machine Cipher.Alg.enc).time : ℕ) := by
  exact AKETicketCollision.bound p I x y correct secure hx hy len diff
