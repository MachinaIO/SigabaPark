import Definitions.Def_Foundations_ThresholdVESSBoundedProver

open Foundations Foundations.ThresholdVESSBoundedProver
open SigabaNeo Cslib Cslib.Probability ROM Cascade.PacketChain Cascade.PacketRoute ShamirRoot
open ThresholdVESSBitPlan ThresholdGSProofStore
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (a : Fin k → ZMod q)

/-- The bounded-coin noninteractive prover constructs the private response slopes from packed witnesses, queries the shared cache, and has statistical error at most the number of field coins times q divided by two to the sampling precision. -/
theorem Foundations.ThresholdVESSBoundedProver.bounded_dealer_precision (w b t n D m L : ℕ) (r : Fin N → Fin d → ZMod q) (h : ROM.Params)
    (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (bits : 2^h.outLen≤q) (wide : h.outLen≤b) (st : ROM.State)
    (sized : ROMHashImpl.Sized h st) (hm : st.table.length≤m) (ht : (tableWord st.table).length≤L) (he : h.outLen≤L)
    (room : ThresholdVESSSaltedCompleteness.cap N k d w b n≤L) (valid : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput)
    (hi : (input H g pk x a w b r st).length≤D) :
    CloseTo ((machine P k d w b t n D m L h.outLen x).run (input H g pk x a w b r st))
      ((ThresholdVESSSaltedROM.prover H g pk x a r w b n h st).map packed)
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  sorry
