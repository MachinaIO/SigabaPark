import Definitions.Def_Foundations_ThresholdGapMultiTape

open Foundations
open Foundations.ThresholdGapMultiTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Probability Cslib.Probability.PMF
open Cslib.Crypto.Protocols.SecretSharing PrimeShamirTapeSchemes ThresholdGapMultiOpening
open scoped ENNReal
variable {q N D : ℕ} [Fact q.Prime]
open Foundations.ThresholdGapMultiTape

theorem Foundations.ThresholdGapMultiTape.bounded_multichallenge_privacy (p : Shamir.Params (ZMod q) (Fin N)) (w b r : ℕ) (hw : 2*q≤2^w)
    (s t : Fin D → ZMod q) (next : Log (Fin D × Fin N) (ZMod q) → Fin D × Fin N) :
    CloseTo (run p w b r s next) (run p w b r t next) (2*(D*(p.threshold*((q:ℝ≥0∞)/2^b)))) := by
  sorry
