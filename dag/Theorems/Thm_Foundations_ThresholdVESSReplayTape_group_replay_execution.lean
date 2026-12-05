import Definitions.Def_Foundations_ThresholdVESSReplayTape

open Foundations Foundations.ThresholdVESSReplayTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSBitPlan RSAHashStages ShamirRoot
open ThresholdVESSSimBatch (bases record)
open ThresholdVESSResponseTape (calculate)
open PrimeShamirTapeSchemes (pack)
open ThresholdElGamalFull (power)
variable {q P k N d : ℕ} [NeZero P] [Fact q.Prime]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

/-- On a prepared board and fixed-width response vector, the replay tape computes the canonical Fiat–Shamir transcript for the supplied field challenge. -/
theorem Foundations.ThresholdVESSReplayTape.group_replay_execution (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q)
    (v : List Bool) (len : v.length=b*count (Coin N d)) :
    (replay q P N d w b).run (encodeTuple [toBits b c.val++v,bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)])=
      PMF.pure (output H g pk x B w b c (transcript H g pk x B c (LinearSigma.unpack q b _ v ∘ idx _))) := by
  sorry
