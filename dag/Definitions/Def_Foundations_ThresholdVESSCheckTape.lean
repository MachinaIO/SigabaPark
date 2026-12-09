import Definitions.Def_Foundations_ThresholdVESSReplayTape
import Definitions.Def_Foundations_ThresholdVESSSaltedChecker
import Definitions.Def_Foundations_CurveAnswer

/-! A deterministic verifier for the response to the public hash query.
It projects the dealer's scalar slots, replays all group equations, and
compares the entire submitted transcript, including the two public bases. -/
namespace Foundations.ThresholdVESSCheckTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSBitPlan RSAHashStages RSAHashWires ShamirRoot ThresholdVESSSimBatch
variable {q P k N d : ℕ} [NeZero P] [Fact q.Prime]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

noncomputable def position (i : Fin (count (Coin N d))) : Fin (count (Slot N d)) :=
  idx _ (Sum.inl ((idx _).symm i))
noncomputable def projection (N d b : ℕ) := ThresholdVESSLinearTape.catWords <| List.ofFn fun i : Fin (count (Coin N d)) =>
  ThresholdVESSBoardTape.read b ((position i).val*b) 4
noncomputable def part (b : ℕ) (s : List Bool) (i : Fin (count (Coin N d))) := (s.drop ((position i).val*b)).take b
theorem width_part (b : ℕ) (s : List Bool) (hs : s.length=b*count (Slot N d)) (i : Fin (count (Coin N d))) :
    (part b s i).length=b := by
  have h := Nat.mul_le_mul_right b (position i).isLt
  simp only [part,List.length_take,List.length_drop,hs]
  rw [Nat.mul_comm b,Nat.succ_mul] at *
  omega

private theorem unpack_at (Q h n : ℕ) (z : List Bool) (j : Fin n) :
    LinearSigma.unpack Q h n z j = (val ((z.drop (j.val*h)).take h) : ℕ) := by
  induction n generalizing z with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [LinearSigma.unpack]
    · simp [LinearSigma.unpack, ih,List.drop_drop,Nat.succ_mul,Nat.add_comm]

noncomputable def request (N d b : ℕ) := tuple [.cat (.reg 0) (projection N d b),.reg 1,.reg 2]
def rawExpr (off : ℕ) := tuple [.reg off,.reg (off+1),.reg (off+2),.reg (off+3)]
noncomputable def machine (q P N d w b : ℕ) [Fact q.Prime] (ks : List ℕ) (L : ℕ) :=
  let m := ThresholdVESSReplayTape.replay q P N d w b
  (seq (save ks (request N d b) ⟨m,m.cost,le_rfl⟩)
    (seq (route (L::ks) (tuple [.reg 0,rawExpr 4])) (CurveAnswer.eqStage L))).M

theorem run (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q)
    (a s u v : List Bool) (hs : s.length=b*count (Slot N d))
    (len : (encodeTuple [a,s,u,v]).length=(output H g pk x B w b c
      (transcript H g pk x B c (ThresholdVESSSaltedChecker.coins b (encodeTuple [a,s,u,v])))).length) :
    let fs := [toBits b c.val,bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false),a,s,u,v]
    let raw := encodeTuple [a,s,u,v]
    (machine q P N d w b (fs.map List.length) raw.length).run (encodeTuple fs)=
      PMF.pure [decide (output H g pk x B w b c (transcript H g pk x B c (ThresholdVESSSaltedChecker.coins b raw))=raw)] := by
  classical
  intro fs raw
  let pieces := ThresholdVESSBoardTape.flat (part (N:=N) (d:=d) b s)
  have length : pieces.length=b*count (Coin N d) := by
    simp [pieces,ThresholdVESSBoardTape.flat,List.length_flatten,List.map_ofFn,Function.comp_def,width_part b s hs,Nat.mul_comm]
  have dec : decodeTuple 4 raw=[a,s,u,v] := decodeTuple_encodeTuple [a,s,u,v]
  have binding : LinearSigma.unpack q b _ pieces ∘ idx (Coin N d)=ThresholdVESSSaltedChecker.coins b raw := by
    funext j
    rw [Function.comp_apply,unpack_at,ThresholdVESSBoardTape.field _ (width_part b s hs)]
    simp [ThresholdVESSSaltedChecker.coins,dec,unpack_at,part,position]
  let expected := output H g pk x B w b c (transcript H g pk x B c (ThresholdVESSSaltedChecker.coins b raw))
  have replay := ThresholdVESSReplayTape.run H g pk x B w b hw hn hb c pieces length
  rw [binding] at replay
  have prep : eval id (encodeTuple fs) fs (request N d b)=encodeTuple [toBits b c.val++pieces,bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)] := by
    simp [request,eval_tuple,eval,projection,ThresholdVESSLinearTape.cat_eval,List.map_ofFn,Function.comp_def,
      fs,pieces,part,ThresholdVESSBoardTape.flat,ThresholdVESSBoardTape.read]
  let m := ThresholdVESSReplayTape.replay q P N d w b
  let act : Stage := ⟨m,m.cost,le_rfl⟩
  have hsave := save_run (fs.map List.length) (request N d b) act fs expected rfl (prep ▸ replay)
  have hl : expected.length=raw.length := len.symm
  have hroute := route_run (raw.length::fs.map List.length) (tuple [.reg 0,rawExpr 4]) (expected::fs) (by simp [hl])
  change (seq _ _).M.run _=_
  rw [followed _ _ _ _ hsave,followed _ _ _ _ hroute]
  exact CurveAnswer.compare raw.length expected raw hl rfl
end Foundations.ThresholdVESSCheckTape
