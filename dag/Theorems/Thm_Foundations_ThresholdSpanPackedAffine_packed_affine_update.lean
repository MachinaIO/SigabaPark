import Definitions.Def_Foundations_ThresholdSpanPackedAffine

open Foundations Foundations.ThresholdSpanPackedAffine
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanMatrixPass (get)
variable {q n : ℕ} [Fact q.Prime]

/-- A single physical tape updates the entire packed field vector by coordinatewise multiply-add with all three operands supplied at runtime. -/
theorem Foundations.ThresholdSpanPackedAffine.packed_affine_update (b : ℕ) (hb : 2*q≤2^b) (a y c : Fin n → ZMod q) :
    (machine q b n).run (encodeTuple [pack b a,pack b y,pack b c])=PMF.pure (pack b (fun i => y i+a i*c i)) := by
  sorry
