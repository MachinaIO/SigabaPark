import Definitions.Def_Foundations_ThresholdVESSSeedProver
import Definitions.Def_Foundations_ThresholdVESSWitnessTape

/-! A bounded-precision noninteractive dealer machine on the public board,
private polynomial and encryption witnesses, and shared cache. The bit depth and scalar encoding width are independent. -/
set_option maxHeartbeats 1000000
namespace Foundations.ThresholdVESSBoundedProver
open SigabaNeo Cslib Cslib.Probability ROM Cascade.PacketChain Cascade.PacketRoute ShamirRoot
open ThresholdVESSBitPlan ThresholdGSProofStore
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
open Yao.PrepWriter GlueP in
noncomputable def swap (D : ℕ) := route D [1,2,3] (tuple [field D 2,field D 1,field D 3])
open Yao.PrepWriter GlueP in
theorem swap_run (D : ℕ) (sl board st : ROM.Word) (hi : (encodeTuple [sl,board,st]).length≤D) :
    (swap D).M.run (encodeTuple [sl,board,st])=PMF.pure (encodeTuple [board,sl,st]) := by
  rw [swap,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have l (v) (hv : v∈[sl,board,st]) := (field_len _ _ hv).trans hi
  simp (config:={decide:=true}) [value_tuple,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l board (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l st (by simp))]
noncomputable def machine (P k d w b t n D m L ell : ℕ) (x : Fin N → ZMod q) :=
  (chain (first D (ThresholdVESSWitnessTape.machine d b k x)) (fun C => chain (swap C)
    (fun E => SigmaParallel.stage (ThresholdVESSSeedProver.machine P k d w b t n E m L ell x)))).M
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (a : Fin k → ZMod q)
noncomputable def input (w b : ℕ) (r : Fin N → Fin d → ZMod q) (st : ROM.State) :=
  encodeTuple [encodeTuple [PrimeShamirTapeSchemes.pack b a,PrimeShamirTapeSchemes.pack b (ThresholdVESSWitnessTape.flat r)],
    ThresholdVESSDealerBatch.packet H g pk w b (plan g pk x a r,(0 : ZMod q)),stateWord st]
theorem run (w b t n D m L : ℕ) (r : Fin N → Fin d → ZMod q) (h : ROM.Params)
    (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (bits : 2^h.outLen≤q) (wide : h.outLen≤b) (st : ROM.State)
    (sized : ROMHashImpl.Sized h st) (hm : st.table.length≤m) (ht : (tableWord st.table).length≤L) (he : h.outLen≤L)
    (room : ThresholdVESSSaltedCompleteness.cap N k d w b n≤L) (valid : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput)
    (hi : (input H g pk x a w b r st).length≤D) :
    (machine P k d w b t n D m L h.outLen x).run (input H g pk x a w b r st)=
      (ThresholdVESSHonestSeed.prover H g pk x a r w b t n h st).map packed := by
  let board := ThresholdVESSDealerBatch.packet H g pk w b (plan g pk x a r,(0 : ZMod q))
  unfold machine input
  have f := first_run D (ThresholdVESSWitnessTape.machine d b k x) (encodeTuple [PrimeShamirTapeSchemes.pack b a,PrimeShamirTapeSchemes.pack b (ThresholdVESSWitnessTape.flat r)]) [board,stateWord st] hi
  conv_rhs at f => rw [ThresholdVESSWitnessTape.run b hb x a r,PMF.pure_map]
  apply pure_chain (first D (ThresholdVESSWitnessTape.machine d b k x)) (fun C => chain (swap C) (fun E => SigmaParallel.stage (ThresholdVESSSeedProver.machine P k d w b t n E m L h.outLen x))) _ _ f
  intro pre
  generalize hcap : (first D (ThresholdVESSWitnessTape.machine d b k x)).bound=C at pre ⊢
  apply pure_chain (swap _) (fun E => SigmaParallel.stage (ThresholdVESSSeedProver.machine P k d w b t n E m L h.outLen x)) _ _ (swap_run C (ThresholdVESSAdvanceTape.slopes x a r b) board (stateWord st) pre)
  intro room'
  exact ThresholdVESSSeedProver.run H g pk x a r w b t n (swap C).bound m L h hw hn hb bits wide st sized hm ht he room valid room'

theorem precision (w b t n D m L : ℕ) (r : Fin N → Fin d → ZMod q) (h : ROM.Params)
    (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (bits : 2^h.outLen≤q) (wide : h.outLen≤b) (st : ROM.State)
    (sized : ROMHashImpl.Sized h st) (hm : st.table.length≤m) (ht : (tableWord st.table).length≤L) (he : h.outLen≤L)
    (room : ThresholdVESSSaltedCompleteness.cap N k d w b n≤L) (valid : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput)
    (hi : (input H g pk x a w b r st).length≤D) :
    CloseTo ((machine P k d w b t n D m L h.outLen x).run (input H g pk x a w b r st))
      ((ThresholdVESSSaltedROM.prover H g pk x a r w b n h st).map packed)
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  rw [run H g pk x a w b t n D m L r h hw hn hb bits wide st sized hm ht he room valid hi]
  exact (ThresholdVESSHonestSeed.law H g pk x a r w b t n hw hn hb hd h st).map packed
end Foundations.ThresholdVESSBoundedProver
