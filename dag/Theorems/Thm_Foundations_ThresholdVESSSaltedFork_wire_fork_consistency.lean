import Definitions.Def_Foundations_ThresholdVESSSaltedFork

open Foundations Foundations.ThresholdVESSSaltedFork
open SigabaNeo Cslib Cslib.Probability.PMF ROM ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSProgrammedProof ThresholdVESSSaltedROM ThresholdVESSSaltedChecker ElGamalStatementSigma
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

/-- Two accepting wire proofs at the same address with different field challenges imply consistency of the decrypted recipient share with the public commitment. -/
theorem Foundations.ThresholdVESSSaltedFork.wire_fork_consistency (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (s t : ROM.State)
    (salt salt' raw raw' ch ch' : Word)
    (same : addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt =
      addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw') salt')
    (hit : s.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt)=some ch)
    (hit' : t.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw') salt')=some ch')
    (ne : ThresholdVESSSaltedROM.challenge q ch≠ThresholdVESSSaltedROM.challenge q ch')
    (ok : verify H g pk x B w b n h s (reply salt raw)=true)
    (ok' : verify H g pk x B w b n h t (reply salt' raw')=true)
    (i : Fin N) (sk : ZMod q) (key : pk i=sk • g) :
    ThresholdVESSSigma.readBits g B sk i • g=ThresholdVESSBitPlan.expected B.commitment (x i) := by
  sorry
