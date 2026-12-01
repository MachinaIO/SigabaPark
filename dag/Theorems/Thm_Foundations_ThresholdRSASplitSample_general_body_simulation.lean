import Definitions.Def_Foundations_ThresholdRSASplitSample

open Foundations Foundations.ThresholdRSASplitSample
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open Cslib.Probability Cslib.Probability.PMF RSAHashStages RSAHashWires ShamirRoot
open ThresholdRSASplitPayload ThresholdRSASplitHeader
open ThresholdRSAAuxPort (draw row)
open PrimeShamirWords (dealer)
open scoped ENNReal
variable {n : ℕ} [NeZero n]

/-- The auxiliary port runs the arbitrary randomized body machine under its own RSA preimage and delivers both honest RSA shares on all residues. -/
theorem Foundations.ThresholdRSASplitSample.general_body_simulation (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (u : ℤ) (m : Word) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hm : m.length=L)
    (hk : (ThresholdRSATwoFull.key d u i).natAbs<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    CloseTo ((service rp n b e L i F).M.run (encodeTuple (input e (ThresholdRSATwoFull.key d u i) m)))
      ((uniformOfFintype (Fin 1 → ZMod n)).bind (fun v => answer rp d u m F (v 0))) ((n:ℝ≥0∞)/2^b) := by
  sorry
