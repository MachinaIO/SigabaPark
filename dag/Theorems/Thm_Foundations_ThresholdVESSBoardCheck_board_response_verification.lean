import Definitions.Def_Foundations_ThresholdVESSBoardCheck

open Foundations Foundations.ThresholdVESSBoardCheck
open SigabaNeo SigabaNeo.Lattices.Algo Cslib GGMHM GlueP ElGamalM RSAHashWires RSAHashStages ShamirRoot
open ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw ThresholdVESSSimBatch
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

/-- A clocked verifier receives the original modular board, field challenge and a correctly framed transcript, computes the public bases, and accepts precisely when the complete transcript equals its canonical replay. -/
theorem Foundations.ThresholdVESSBoardCheck.board_response_verification (w b : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q)
    (a s u v : List Bool) (shape : [a,s,u,v].map List.length=frameSizes N d w b) :
    let raw := encodeTuple [a,s,u,v]
    (check P k d w b x).run (encodeTuple [encodeTuple (ThresholdVESSRawWires.fields H g pk B w b c),raw])=
      PMF.pure [decide (output H g pk x B w b c (transcript H g pk x B c (ThresholdVESSSaltedChecker.coins b raw))=raw)] := by
  sorry
