import Definitions.Def_Foundations_ThresholdVESSResponseTape

/-! Clocked transcript replay for salted verification. The tape computes
the response slots and the modular group coordinates of the proof. -/
namespace Foundations.ThresholdVESSReplayTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSBitPlan RSAHashStages ShamirRoot
open ThresholdVESSSimBatch (bases record)
open ThresholdVESSResponseTape (calculate)
open PrimeShamirTapeSchemes (pack)
open ThresholdElGamalFull (power)
variable {q P k N d : ℕ} [NeZero P] [Fact q.Prime]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

theorem record_eq (w b : ℕ) (c : ZMod q) (r : Fin (count (Coin N d)) → ZMod q) :
    record w b posAt negAt (baseAt H g pk x B true) (baseAt H g pk x B false) (fun i => PrimeShamirWords.eval (formAt i) c r)=
      output H g pk x B w b c (transcript H g pk x B c (r ∘ idx _)) := by
  let R : Coin N d → ZMod q := r ∘ idx _
  let V := transcript H g pk x B c R
  have hr : scalarAt H V=R := by
    funext a;rcases a with ⟨ij,j⟩|i
    · fin_cases j <;> rfl
    · rfl
  have pair (j : Branch N d) : pairAt H V j=commitment g (statement g pk x B j) (R (response j)) (challenge c R j) := by
    rcases j with ⟨ij,z⟩|i
    · cases z <;> rfl
    · rfl
  change encodeTuple [_,_,_,_]=encodeTuple [_,pack b (fun i => Sum.elim (scalarAt H V) _ ((idx _).symm i)),_,_]
  rw [hr]
  congr 2
  · apply congrArg encodeTuple
    apply congrArg List.ofFn
    funext i
    apply congrArg (ThresholdRSAUnitTape.word w)
    let j := coordAt i
    change power _ (PrimeShamirWords.eval (formAt (posAt i)) c r)*power _ (PrimeShamirWords.eval (formAt (negAt i)) c r)=(coord (pairAt H V j.1) j.2).toMul.val
    rw [pair,powers H]
    simp [baseAt,j,posAt,negAt,coordAt,formAt,values,R]
  · apply congrArg (fun z => z::[bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)]);apply congrArg (pack b);funext i;exact values c r _

def widths (N d w b : ℕ) := [b+b*count (Coin N d),w*count (Coord N d),w*count (Coord N d)]
noncomputable def replay (q P N d w b : ℕ) [Fact q.Prime] :=
  (Carry.onFirst (calculate b (List.ofFn (formAt (q:=q) (N:=N) (d:=d)))) (bytes (widths N d w b))).andThenLin
    (ThresholdVESSSimBatch.finish P w b (posAt (N:=N) (d:=d)) negAt).M

theorem run (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q)
    (v : List Bool) (len : v.length=b*count (Coin N d)) :
    (replay q P N d w b).run (encodeTuple [toBits b c.val++v,bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)])=
      PMF.pure (output H g pk x B w b c (transcript H g pk x B c (LinearSigma.unpack q b _ v ∘ idx _))) := by
  let r := LinearSigma.unpack q b (count (Coin N d)) v
  let fs := formAt (q:=q) (N:=N) (d:=d)
  let X := toBits b c.val++v
  let u := baseAt H g pk x B true
  let z := baseAt H g pk x B false
  have h := ThresholdVESSResponseTape.execution b hb (List.ofFn fs) (toBits b c.val) v (length_toBits ..) len
  rw [ModArith.toBits_lt_val (show c.val<2^b by have := c.val_lt;omega),ZMod.natCast_zmod_val] at h
  have mid : PrimeShamirWords.output b (List.ofFn fs) c r=pack b (fun i => PrimeShamirWords.eval (fs i) c r) := by
    simp [PrimeShamirWords.output,PrimeShamirTapeSchemes.pack,List.map_ofFn,Function.comp_def]
  change (calculate b (List.ofFn fs)).run X=PMF.pure (PrimeShamirWords.output b (List.ofFn fs) c r) at h
  rw [mid] at h
  have cap : (encodeTuple [X,bases w u,bases w z]).length≤bytes (widths N d w b) := by simp [enc_len,widths,X,len]
  change (replay q P N d w b).run (encodeTuple [X,bases w u,bases w z])=_
  rw [replay,Machine.run_andThenLin,SchnorrM.SchnorrImpl.frame_append X _,Carry.run_onFirst _ _ _ _ (by simpa [SchnorrM.SchnorrImpl.frame_append] using cap),h,PMF.pure_map,PMF.pure_bind]
  change (ThresholdVESSSimBatch.finish P w b _ _).M.run (encodeTuple [_,bases w u,bases w z])=_
  exact (ThresholdVESSSimBatch.finish_run w b hw hn (by omega) posAt negAt u z (fun i => PrimeShamirWords.eval (fs i) c r)).trans <| congrArg PMF.pure (record_eq H g pk x B w b c r)
end Foundations.ThresholdVESSReplayTape
