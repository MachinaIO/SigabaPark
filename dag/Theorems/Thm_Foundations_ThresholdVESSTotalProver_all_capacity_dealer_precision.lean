import Definitions.Def_Foundations_ThresholdVESSTotalProver

open Foundations Foundations.ThresholdVESSTotalProver
open SigabaNeo Cslib Cslib.Probability ROM ShamirRoot Cascade.PacketRoute
open ThresholdVESSBitPlan ThresholdVESSProgrammedProof ThresholdGSProofStore
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)

/-- The packed, bounded-precision prover has the stated statistical error on both sides of the public capacity test, including exact empty proof and unchanged store when the hash request is oversized. -/
theorem Foundations.ThresholdVESSTotalProver.all_capacity_dealer_precision (w b t n D m L : ℕ) (h : ROM.Params) (hw : 2*P≤2^w) (hn : 1<P)
    (hb : 2*q≤2^b) (hd : q≤2^d) (bits : 2^h.outLen≤q) (wide : h.outLen≤b)
    (st : ROM.State) (sized : ROMHashImpl.Sized h st) (hm : st.table.length≤m) (ht : (tableWord st.table).length≤L)
    (he : h.outLen≤L) (room : min (ThresholdVESSSaltedCompleteness.cap N k d w b n) h.maxInput≤L)
    (hi : (ThresholdVESSBoundedProver.input H g pk x a w b r st).length≤D) :
    CloseTo ((machine P k d w b t n D m L h x).run (ThresholdVESSBoundedProver.input H g pk x a w b r st))
      ((ThresholdVESSSaltedROM.prover H g pk x a r w b n h st).map packed)
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  sorry
