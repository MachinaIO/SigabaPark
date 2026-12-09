import Definitions.Def_Foundations_OneAssociatedSigningTrial

open Foundations
open SigabaNeo Cslib Turing OneAssociatedGame OneAssociatedSemantic
open RejectionGuess (avg)
open OneAssociatedSigningMachine (inner machine)
open Foundations.OneAssociatedSigningTrial

theorem solution (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (j : ℕ) (b : Bool) :
    OneAssociatedCCA.risk p E I b A j = prob ((uniformWord p.cipher.keyLen).bind (forgery p E I A j b)) (·=true) := by
  exact OneAssociatedSigningTrial.probability p E I A j b
