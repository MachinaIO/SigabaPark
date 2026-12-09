import Definitions.Def_Foundations_OneAssociatedSigningBudget

open Foundations
open SigabaNeo Cslib OneAssociatedGame OneAssociatedSigningMachine
open OneAssociatedSigningInline (base span)
open Foundations.OneAssociatedSigningBudget

theorem solution (p : Params) (E : Impl Cipher.sig) (A : Machine 2) (lim j : ℕ) (ke : W) (hk : ke.length=p.cipher.keyLen) (b : Bool) :
    (machine p E ke b A lim j).cost≤upper p E A lim j := by
  exact OneAssociatedSigningBudget.cost p E A lim j ke hk b
