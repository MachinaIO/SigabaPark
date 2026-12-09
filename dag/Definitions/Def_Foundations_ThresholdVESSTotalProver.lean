import Definitions.Def_Foundations_ThresholdVESSBoundedProver
import Definitions.Def_Foundations_ThresholdVESSRejectLaw

/-! The honest dealer handles both sides of the public hash capacity test.
For an oversized request it returns the empty proof and the original state. -/
namespace Foundations.ThresholdVESSTotalProver
open SigabaNeo Cslib Cslib.Probability ROM ShamirRoot Cascade.PacketRoute
open ThresholdVESSBitPlan ThresholdVESSProgrammedProof ThresholdGSProofStore
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
open GlueP Yao.PrepWriter in
noncomputable def reject (D : ℕ) := route D [1,2,3] (tuple [lit [],field D 3])
open GlueP Yao.PrepWriter in
theorem rejected (D : ℕ) (w b s : ROM.Word) (hi : (encodeTuple [w,b,s]).length≤D) :
    (reject D).M.run (encodeTuple [w,b,s])=PMF.pure (encodeTuple [[],s]) := by
  rw [reject,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have l := (field_len [w,b,s] s (by simp)).trans hi
  simp (config:={decide:=true}) [value_tuple,field,slice,lit,env,port,ld,updApp,Function.update_apply,List.take_of_length_le l]
noncomputable def machine (P k d w b t n D m L : ℕ) (h : ROM.Params) (x : Fin N → ZMod q) :=
  if ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput then
    ThresholdVESSBoundedProver.machine P k d w b t n D m L h.outLen x else (reject D).M

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)
theorem precision (w b t n D m L : ℕ) (h : ROM.Params) (hw : 2*P≤2^w) (hn : 1<P)
    (hb : 2*q≤2^b) (hd : q≤2^d) (bits : 2^h.outLen≤q) (wide : h.outLen≤b)
    (st : ROM.State) (sized : ROMHashImpl.Sized h st) (hm : st.table.length≤m) (ht : (tableWord st.table).length≤L)
    (he : h.outLen≤L) (room : min (ThresholdVESSSaltedCompleteness.cap N k d w b n) h.maxInput≤L)
    (hi : (ThresholdVESSBoundedProver.input H g pk x a w b r st).length≤D) :
    CloseTo ((machine P k d w b t n D m L h x).run (ThresholdVESSBoundedProver.input H g pk x a w b r st))
      ((ThresholdVESSSaltedROM.prover H g pk x a r w b n h st).map packed)
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  by_cases fits : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput
  · rw [machine,if_pos fits]
    exact ThresholdVESSBoundedProver.precision H g pk x a w b t n D m L r h hw hn hb hd bits wide st sized hm ht he
      (by rwa [min_eq_left fits] at room) fits hi
  · rw [machine,if_neg fits,ThresholdVESSBoundedProver.input,rejected D _ _ _ hi]
    let B := plan g pk x a r
    have eq : ThresholdVESSSaltedROM.prover H g pk x a r w b n h st=PMF.pure ([],st) := by
      unfold ThresholdVESSSaltedROM.prover real
      trans (ThresholdVESSFirstRound.first g pk x a r).bind (fun _ => PMF.pure ([],st))
      · apply Probability.PMF.bind_congr_on_support
        intro z _
        trans (uniformWord n).bind (fun _ => PMF.pure ([],st))
        · apply Probability.PMF.bind_congr_on_support
          intro salt hs
          have width := ThresholdVESSSaltedCompleteness.width H g pk x B w b z [] salt
          rw [BitString.length_of_mem_support_uniformList hs] at width
          exact if_neg (fun addr => fits (width ▸ addr))
        · simp
      · simp
    rw [eq,PMF.pure_map]
    exact (CloseTo.refl _).mono (by positivity)
end Foundations.ThresholdVESSTotalProver
