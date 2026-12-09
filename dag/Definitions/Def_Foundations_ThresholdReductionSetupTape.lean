import Definitions.Def_Foundations_PrimeShamirTapePrivacy
import Definitions.Def_Foundations_ThresholdGSReduction
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! Replacing the ideal initialization of the adaptive CPA and GS reductions by
the fair-bit tape dealer. Subsequent oracle computations keep their typed
interfaces. The error applies to the whole game, including its final state. -/
namespace Foundations.ThresholdReductionSetupTape
open Cslib Probability Cslib.Probability.PMF SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
open Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull
open scoped ENNReal
variable {q N : ℕ} [Fact q.Prime]

theorem draws_close (b k : ℕ) : CloseTo (LinearSigma.draws q b k) (uniformOfFintype (Fin k → ZMod q))
    ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  let U := uniformOfFintype (Fin k → ZMod q)
  let μ := LinearSigma.draws q b k
  have he (v : Fin k → ZMod q) : CloseTo μ (μ.map (·+v)) ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
    have hh := LinearSigma.draws_shift b k v id
    simp only [id_eq,PMF.map_id] at hh
    exact fun E => (hh E).1
  have hb := CloseTo.bind_right U (f := fun _ => μ) (g := fun v => μ.map (·+v)) (fun v _ => he v)
  have hu (r : Fin k → ZMod q) : U.map (r+·)=U := uniformOfFintype_map_equiv (Equiv.addLeft r)
  have mix : (U.bind fun v => μ.map (·+v))=U := by
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    change (μ.bind fun r => U.map (r+·))=U
    simp only [hu,PMF.bind_const]
  rw [PMF.bind_const,mix] at hb
  exact hb

theorem setup_close {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (p : Shamir.Params (ZMod q) (Fin N))
    (L : Finset (Fin N)) (a : ZMod q) :
    CloseTo (PrimeShamirTapePrivacy.view w b (shamirRow p) L a)
      ((uniformOfFintype (Shamir.Randomness p)).map (fun r j => Shamir.share p r a (j:L)))
      ((p.threshold:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  rw [PrimeShamirTapePrivacy.view_law hw]
  simp only [shamir_eval]
  exact (draws_close b p.threshold).map _

variable {G Msg Ct K D : Type} [CommGroup G]

noncomputable def cpa (w b : ℕ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (c : ThresholdElGamalFull.Cipher G Msg Ct K) (g : G) (A : Adversary L q G Msg Ct) (bit : Bool) : PMF Bool :=
  (uniformOfFintype (ZMod q)).bind fun a =>
  let pk := power g a
  (PrimeShamirTapePrivacy.view w b (shamirRow p) L 0).bind fun v =>
  ProbComp.eval ((ProbOracleComp.simulate (substitute (q := q) c g pk (publicShares p L g pk v))
    (A pk v)).run (encOracle (q := q) c g pk bit))

theorem cpa_close {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (p : Shamir.Params (ZMod q) (Fin N))
    (L : Finset (Fin N)) (hl : L.card=p.threshold) (c : ThresholdElGamalFull.Cipher G Msg Ct K) (g : G) (hg : g^q=1)
    (A : Adversary L q G Msg Ct) (bit : Bool) :
    CloseTo (cpa w b p L c g A bit) (thresholdGame p L c g A bit) ((p.threshold:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  rw [← game_eq p L hl c g hg A bit]
  unfold cpa ordinaryGame reduction
  simp only [ProbComp.eval_bind,ProbComp.eval_uniform,ProbOracleComp.run_bind,ProbOracleComp.run_sample]
  apply CloseTo.bind_right
  intro a _
  have h := (setup_close hw b p L 0).bind_left (fun v => ProbComp.eval
    ((ProbOracleComp.simulate (substitute (q := q) c g (power g a) (publicShares p L g (power g a) v))
      (A (power g a) v)).run (encOracle (q := q) c g (power g a) bit)))
  simpa only [PMF.bind_map,Function.comp_def] using h

variable [DecidableEq D]

noncomputable def gs (w b : ℕ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (c : ThresholdElGamalFull.Cipher G Msg Ct K) (tag : G → D → G) (valid : ThresholdGSReduction.CT G Ct → D → Bool) (g : G)
    (A : ThresholdGSReduction.Adv q L G Msg Ct D) (bit : Bool) : PMF (Bool × Finset D) :=
  (uniformOfFintype (ZMod q)).bind fun a =>
  let pk := power g a
  (PrimeShamirTapePrivacy.view w b (shamirRow p) L 0).bind fun v =>
  ProbOracleComp.runWith (ThresholdGSReduction.oracle (q := q) c tag valid g pk bit none
    (fun u => some (power u a))) (ProbOracleComp.simulate (ThresholdGSReduction.handler p L v)
      (A pk (publicShares p L g pk v) v)) ∅

theorem gs_close {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (p : Shamir.Params (ZMod q) (Fin N))
    (L : Finset (Fin N)) (hl : L.card=p.threshold) (c : ThresholdElGamalFull.Cipher G Msg Ct K)
    (tag : G → D → G) (valid : ThresholdGSReduction.CT G Ct → D → Bool) (g : G) (hg : ∀ v : G, v^q=1)
    (A : ThresholdGSReduction.Adv q L G Msg Ct D) (bit : Bool) :
    CloseTo (gs w b p L c tag valid g A bit) (ThresholdGSReduction.threshold p L c tag valid g A bit)
      ((p.threshold:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  rw [← ThresholdGSReduction.reduction_law p L hl c tag valid g hg A bit]
  unfold gs ThresholdGSReduction.ordinary ThresholdGSReduction.reduction
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbComp.eval_uniform]
  apply CloseTo.bind_right
  intro a _
  let pk := power g a
  let O := ThresholdGSReduction.oracle (q := q) c tag valid g pk bit none (fun u => some (power u a))
  have h := (setup_close hw b p L 0).bind_left (fun v => ProbOracleComp.runWith O
    (ProbOracleComp.simulate (ThresholdGSReduction.handler p L v) (A pk (publicShares p L g pk v) v)) ∅)
  simpa only [PMF.bind_map,Function.comp_def] using h

end Foundations.ThresholdReductionSetupTape
