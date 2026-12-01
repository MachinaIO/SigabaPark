import Definitions.Def_Foundations_ThresholdSpanPackedAffine
import Definitions.Def_Foundations_ThresholdVESSHonestSeed
import Definitions.Def_Foundations_ThresholdVESSBoardCheck

/-! The honest response tape projects the initial scalar slots, updates all
coordinates with the challenge and secret slopes, and serializes the complete
transcript by modular group replay. -/
namespace Foundations.ThresholdVESSAdvanceTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot
open ThresholdVESSSimSchedule ThresholdVESSSimLaw ThresholdVESSBitPlan ThresholdVESSSimBatch
open ThresholdVESSBoardCheck (frameSizes baseSize)
open ThresholdVESSLinearTape (catWords cat_eval)
open PrimeShamirTapeSchemes (pack)
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
abbrev scalarCount (N d : ℕ) := count (Coin N d)
noncomputable def collect (N d b : ℕ) := tuple [
  catWords (List.replicate (scalarCount N d) (.reg 0)),
  catWords (List.ofFn (fun i : Fin (scalarCount N d) =>
    ThresholdSpanMatrixPass.get b 3 (ThresholdVESSCheckTape.position i))),.reg 1]
noncomputable def machine (q P N d w b : ℕ) [Fact q.Prime] :=
  let m := scalarCount N d
  let ks := b::b*m::frameSizes N d w b
  let spread := route [b,b*m,bytes (frameSizes N d w b)] (.cat (tuple [.reg 0,.reg 1]) (.reg 2))
  (seq spread (seq (save ks (collect N d b) (SigmaParallel.stage (ThresholdSpanPackedAffine.machine q b m)))
    (route (b*m::ks) (tuple [.cat (.reg 1) (.reg 0),.reg 5,.reg 6])))).M.andThenLin
    (ThresholdVESSReplayTape.replay q P N d w b)

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)
noncomputable def slopes (b : ℕ) := pack b (fun i => ThresholdVESSHonestAffine.slope x a r ((idx (Coin N d)).symm i))
theorem run (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (ch : List Bool) (R : Coin N d → ZMod q) :
    let B := plan g pk x a r
    let c := ThresholdVESSSaltedROM.challenge q ch
    let raw := output H g pk x B w b 0 (transcript H g pk x B 0 R)
    (machine q P N d w b).run (encodeTuple [toBits b c.val,slopes x a r b,raw]) =
      PMF.pure (ThresholdVESSHonestSeed.advance H g pk x a r w b raw ch) := by
  intro B c raw
  let V := transcript H g pk x B 0 R
  let us := bases w (baseAt H g pk x B true)
  let vs := bases w (baseAt H g pk x B false)
  let ax := encodeTuple (List.ofFn fun i : Fin (count (Coord N d)) => ThresholdRSAUnitTape.word w (coord (pairAt H V (coordAt i).1) (coordAt i).2).toMul.val)
  let slots := fun i : Fin (count (Slot N d)) => Sum.elim (scalarAt H V) (fun j => -challenge 0 (scalarAt H V) j) ((idx _).symm i)
  let sx := pack b slots
  let sl := slopes x a r b
  let fs := [toBits b c.val,sl,ax,sx,us,vs]
  let ks := b::b*scalarCount N d::frameSizes N d w b
  have layout : fs.map List.length=ks := by
    simp [fs,ks,sl,slopes,ax,sx,us,vs,scalarCount,frameSizes,baseSize,enc_len,bytes,ThresholdRSAUnitTape.word,List.map_ofFn,List.ofFn_const,Function.comp_def,Nat.mul_comm] <;> ring
  have sizeRaw := ThresholdVESSBoardCheck.sizes H g pk x B w b 0 V
  have sp := route_run [b,b*scalarCount N d,bytes (frameSizes N d w b)] (.cat (tuple [.reg 0,.reg 1]) (.reg 2))
    [toBits b c.val,sl,raw] (by simp [sl,slopes,scalarCount,show raw.length=_ from sizeRaw])
  have rawEq : raw=encodeTuple [ax,sx,us,vs] := rfl
  change _=PMF.pure (encodeTuple [toBits b c.val,sl]++raw) at sp
  conv_rhs at sp => rw [rawEq,←GGMHM.encodeTuple_append']
  change _=PMF.pure (encodeTuple fs) at sp
  have orig (i : Fin (scalarCount N d)) : slots (ThresholdVESSCheckTape.position i)=R ((idx _).symm i) := by
    simp only [slots,ThresholdVESSCheckTape.position,Equiv.symm_apply_apply,Sum.elim_inl]
    rcases (idx (Coin N d)).symm i with ⟨ij,j⟩|z
    · fin_cases j <;> rfl
    · rfl
  let upd := fun i : Fin (scalarCount N d) => R ((idx _).symm i)+c*ThresholdVESSHonestAffine.slope x a r ((idx _).symm i)
  have arg : eval id (encodeTuple fs) fs (collect N d b)=encodeTuple [
      pack b (fun _ : Fin (scalarCount N d) => c),pack b (fun i => R ((idx _).symm i)),sl] := by
    simp only [collect,eval_tuple,cat_eval,fs,eval,List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      List.map_replicate,List.map_ofFn,Function.comp_def,sx,ThresholdSpanMatrixPass.get,ThresholdGSFlatVector.slice,orig]
    simp only [pack,List.ofFn_const]
  have mul := ThresholdSpanPackedAffine.run b hb (fun _ : Fin (scalarCount N d) => c) (fun i => R ((idx _).symm i))
    (fun i => ThresholdVESSHonestAffine.slope x a r ((idx _).symm i))
  have saved := save_run ks (collect N d b) (SigmaParallel.stage (ThresholdSpanPackedAffine.machine q b (scalarCount N d)))
    fs (pack b upd) layout (arg ▸ mul)
  have rt := route_run (b*scalarCount N d::ks) (tuple [.cat (.reg 1) (.reg 0),.reg 5,.reg 6]) (pack b upd::fs) (by simp [layout])
  change _=PMF.pure (encodeTuple [toBits b c.val++pack b upd,us,vs]) at rt
  rw [machine,Machine.run_andThenLin,followed _ _ _ _ sp,followed _ _ _ _ saved,rt,PMF.pure_bind]
  rw [ThresholdVESSReplayTape.run H g pk x B w b hw hn hb c _ (PrimeShamirTapeSchemes.pack_length b upd),PrimeShamirTapeSchemes.unpack_pack (show q≤2^b by omega) upd]
  unfold ThresholdVESSHonestSeed.advance
  rw [show ThresholdVESSSaltedChecker.coins b raw=R from ThresholdVESSSaltedChecker.recover H g pk x B w b (by omega) 0 R]
  simp [upd,Function.comp_def,c,B]
end Foundations.ThresholdVESSAdvanceTape
