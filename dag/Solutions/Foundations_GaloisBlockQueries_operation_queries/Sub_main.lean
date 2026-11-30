import Definitions.Def_Foundations_GaloisBlockQueries

open Foundations
open SigabaNeo Cslib GaloisCounter GaloisLengths Probability.PMF
open Foundations.GaloisBlockQueries

theorem solution {F : Type} [Field F] [DecidableEq F] (block : Block ≃ F) (tag : (Length × Length) ↪ F) (repr : Bits ≃ F)
    (n : Nonce) (x : Input) (g : Bits → Bits) :
    OracleComp.IsQueryBounded (operation block tag repr n x) ((x.ct.length+15)/16+2) ∧
    eval g (operation block tag repr n x) =
      (encrypt block tag (repr ∘ g ∘ wire) n x,fun t => decrypt block tag (repr ∘ g ∘ wire) n (x,t)) := by
  exact GaloisBlockQueries.correct block tag repr n x g
