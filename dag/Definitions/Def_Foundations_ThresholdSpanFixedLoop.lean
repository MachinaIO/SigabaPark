import Definitions.Def_Foundations_ThresholdSpanScheduledTape
import Definitions.Def_Foundations_BLSAggregateRepeat
/-! A single counted loop re-enters a body containing two physical microsteps.
The count is the number of equations and the framed state has constant width. -/
set_option maxHeartbeats 1000000
namespace Foundations.ThresholdSpanFixedLoop
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing CurveField ShamirRoot RSAHashStages RSAHashWires
open ThresholdSpanBufferTape ThresholdSpanRoundState ThresholdSpanScheduledTape ThresholdSpanPackedRows ThresholdSpanSolverStep
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]
def cap (q m n : ℕ) := bytes [sizeWord q m n]
def word (z : ℕ × State q m n) := encodeTuple [encoded z]
theorem length (z : ℕ × State q m n) (hz : z.1 ≤ m+1) : (word z).length=cap q m n := by
  simp [word,cap,enc_len,enc_length z hz]
noncomputable def body (q m n : ℕ) [Fact q.Prime] := seq (micro q m n) (micro q m n)
noncomputable def loop (q m n : ℕ) [Fact q.Prime] := BLSAggregateRepeat.machine (body q m n).M (sizeWord q m n) (m+1)
/-- The physical clock pays the same body time once for each equation. -/
theorem additive_clock (q m n : ℕ) [Fact q.Prime] :
    let C := 2*sizeWord q m n+1
    let I := GGMHM.idM C
    let B := (body q m n).M
    (loop q m n).time = ((2*C+2)+MLoop.time0 C (m+1)+2+
      MLoop.time4 (C+I.time)+MRoutine.machTime I+(2*I.time+2))+
      (m+1)*(MLoop.bodyTime B I (C+I.time) (m+1)+1) := by
  dsimp only
  rw [loop,BLSAggregateRepeat.machine,MLoop.time_loopMachine]
  unfold MLoop.loopTime MLoop.mainTime
  omega
theorem count_tick (z : ℕ × State q m n) : (tick z).1≤z.1 := by
  obtain ⟨_|k,s⟩ := z <;> simp [tick]
theorem count_iter (k : ℕ) (z : ℕ × State q m n) : ((tick^[k]) z).1≤z.1 := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => exact (ih (tick z)).trans (count_tick z)
theorem body_run (z : ℕ × State q m n) (hz : z.1 ≤ m+1) :
    (body q m n).M.run (encoded z)=PMF.pure (encoded ((tick^[2]) z)) := by
  rw [body,followed _ _ _ _ (micro_run z.1 z.2 hz)]
  exact micro_run (tick z).1 (tick z).2 ((count_tick z).trans hz)
theorem loop_run (z : ℕ × State q m n) (hz : z.1 ≤ m+1) :
    (loop q m n).run (word z)=PMF.pure (word (((tick^[2])^[m+1]) z)) := by
  let f := fun y : ℕ × State q m n => PMF.pure ((tick^[2]) y)
  let I := fun (_ : ℕ) (y : ℕ × State q m n) => y.1 ≤ m+1
  have h := BLSAggregateRepeat.law (body q m n).M (sizeWord q m n) (m+1) encoded f I
    (fun _ y hy => (enc_length y hy).le)
    (fun _ y hy => (body_run y hy).trans (PMF.pure_map _ _).symm)
    (fun _ y hy v hv => by
      have e : v=(tick^[2]) y := by simpa only [f,PMF.support_pure,Set.mem_singleton_iff] using hv
      exact e ▸ (count_iter 2 y).trans hy) z hz
  have pow (k : ℕ) (y : ℕ × State q m n) :
      BLSAggregateRepeat.rounds f k y=PMF.pure (((tick^[2])^[k]) y) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => rw [BLSAggregateRepeat.rounds,Function.iterate_succ_apply];exact (PMF.pure_bind ..).trans (ih _)
  rw [pow,PMF.pure_map] at h
  exact h
noncomputable def initial (q m n : ℕ) [Fact q.Prime] := route (dims q (m+1) n) (.framed (tuple [.literal (timer (m+1) (m+1)),
  tuple [.reg 0,.literal (data (fun _ : Fin (m+1) => ThresholdSpanPaddedRounds.zeroRow (F:=ZMod q) (n:=n))),
    .literal [true],.literal (zeros q n)]]))
noncomputable def finalStage (q m n : ℕ) := seq (route [sizeWord q m n] (.reg 0)) (seq
  (route [m+1,bytes (sizes q m n)] (.reg 1)) (route (sizes q m n) (tuple [.reg 2,.reg 3])))
theorem initial_run (a : Rows q m n) : (initial q m n).M.run (encodeTuple [data a])=PMF.pure (word (m+1,seed a)) := by
  rw [initial,route_run _ _ _ (by simp [data,dims])]
  simp [word,encoded,ThresholdSpanScheduledTape.fields,seed,eval_tuple,eval,zeros]
  rw [encodeTuple_single,frame_id]
theorem final_run (z : ℕ × State q m n) (hz : z.1 ≤ m+1) :
    (finalStage q m n).M.run (word z)=PMF.pure (output z.2.ok z.2.x) := by
  have a := route_run [sizeWord q m n] (.reg 0) [encoded z] (by simp [enc_length z hz])
  have b := route_run [m+1,bytes (sizes q m n)] (.reg 1) [timer (m+1) z.1,encodeTuple (ThresholdSpanScheduledTape.fields z.2)] (by simp [timer_len hz,enc_len,lengths])
  change _=PMF.pure (encoded z) at a
  change _=PMF.pure (encodeTuple (ThresholdSpanScheduledTape.fields z.2)) at b
  rw [word,finalStage,followed _ _ _ _ a,encoded,followed _ _ _ _ b,route_run _ _ _ (lengths z.2)]
  rfl
noncomputable def machine (q : ℕ) [Fact q.Prime] (n : ℕ) : ℕ → Stage
  | 0 => constant q 0 n true
  | m+1 => seq (initial q m n) (seq (SigmaParallel.stage (loop q m n)) (finalStage q m n))
theorem law (rs : Fin m → ThresholdSpanEliminate.Row (ZMod q) n) : Runs (machine q n m) rs := by
  cases m with
  | zero => exact ⟨true,fun _ => 0,constant_run rs true,by simp [agrees,ThresholdSpanEliminate.solve]⟩
  | succ m =>
    let z := (((tick^[2])^[m+1]) (m+1,seed rs))
    have count : z.1 ≤ m+1 := by dsimp only [z];rw [←Function.iterate_mul];exact count_iter _ _
    refine ⟨z.2.ok,z.2.x,?_,(paired rs).symm⟩
    rw [machine,followed _ _ _ _ (initial_run rs),followed _ _ _ _ (loop_run _ le_rfl)]
    exact final_run z count
end Foundations.ThresholdSpanFixedLoop
