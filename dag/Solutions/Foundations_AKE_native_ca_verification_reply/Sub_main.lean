import Definitions.Def_Foundations_AKENativeCA

open Foundations
open SigabaNeo Cslib AKEPartner AKEOneFlows
open Turing.MultiTapeTM (frame)
open AKENativeCA

theorem solution (g : Config) (pk sk : W) (c : Cert) (book : List (W × W)) :
    ports g pk sk (1,encodeTuple [payload c.owner,c.stamp]) book =
      (check g pk c).map (fun w => (encBit (w==[true]),book)) := by
  exact AKENativeCA.verifying g pk sk c book
