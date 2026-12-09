import Definitions.Def_Foundations_OneAssociatedSigningCost

open Foundations
open SigabaNeo Cslib Tape Tape.Prog HashSignS EtMR EtMM ElGamalM GlueP GGMHM MRoutine SchnorrIDR
open OneAssociatedGame (Params W)
open Foundations.OneAssociatedSigningCost

theorem solution (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (A : Machine 2) (lim m : ℕ)
    (hm : OneAssociatedChoice.overhead (OneAssociatedSigningInline.base A p E ke) (E.machine Cipher.Alg.enc).cost≤ m) :
    let S := OneAssociatedSigningInline.span (OneAssociatedSigningInline.base A p E ke) lim
    (OneAssociatedSigningInline.machine A p E ke b lim).cost ≤ CSM.RedJointCost.factorFor 2 1*(work p A.time m lim S)^20*A.cost := by
  exact OneAssociatedSigningCost.inline p E ke b A lim m hm
