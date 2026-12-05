import Definitions.Def_Foundations_ThresholdBLSGroupReply

open Foundations
open Foundations.ThresholdBLSGroupReply
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear
open ThresholdBLSRowTape ThresholdBLSSelection RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes (pack)
variable {N : ℕ} (counts : Fin N → ℕ)
variable (P : Certified.Params)

theorem Foundations.ThresholdBLSGroupReply.grouped_rejection (B : ℕ) (h c b v : W) (hr : (encodeTuple [[],h]).length≤B)
    (hp : (encodeTuple [c,b,v]).length≤B) :
    (machine counts P B).run (encodeTuple [encodeTuple [[],h],encodeTuple [c,b,v]])=PMF.pure [] := by
  sorry
