import Definitions.Def_Foundations_SigmaAdaptiveStop
import Definitions.Def_Foundations_SigmaAdaptiveSpliceCost

namespace Foundations.SigmaAdaptiveQueue
open SigabaNeo Cslib SigmaSessionInitTape SigmaReplayLoop SigmaReplayQueue GQTape RSAHashWires RSAHashStages ShamirRoot
structure Config where
  g : ℕ
  n : ℕ
  record : ℕ
  B : ℕ
  a : ℕ
  K : ℕ
  solver : Machine
def slot (i : Config) := 2*(SigmaAdaptiveSplice.width i.g i.n+i.record)+2
def packet (i : Config) (b p r : List Bool) := encodeTuple [SigmaAdaptiveSplice.job i.g i.n b p,r]
theorem bytes (i : Config) (b p r : List Bool) (hb : b.length ≤ i.g) (hp : p.length ≤ i.n) (hr : r.length=i.record) :
    (packet i b p r).length=slot i := by
  simp [packet,slot,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,hr,SigmaAdaptiveSplice.job_width _ _ _ _ hb hp];omega
noncomputable def sample (i : Config) := Carry.onFirst (SigmaAdaptiveSplice.machine i.g i.n) (slot i)
noncomputable def finish (i : Config) := SigmaReplayFixedWidth.backend (i.a+1) i.solver
noncomputable def trial (i : Config) := (sample i).andThenLin (finish i)
noncomputable def kernel (i : Config) (w : List Bool) := ((trial i).run w).map SigmaReplayClosedQueue.read
theorem sample_run (i : Config) (b p r : List Bool) (hb : b.length ≤ i.g) (hp : p.length ≤ i.n) (hr : r.length=i.record) :
    (sample i).run (packet i b p r)=
      (uniformWord i.g).bind fun c => (uniformWord i.n).map fun v => encodeTuple [SigmaAdaptiveSplice.tapes i.g i.n b p c v,r] := by
  let u := SigmaAdaptiveSplice.job i.g i.n b p
  have length := bytes i b p r hb hp hr
  have carry := Carry.run_onFirst (SigmaAdaptiveSplice.machine i.g i.n) (slot i) u (encodeTuple [r]) length.le
  rw [SigmaAdaptiveSplice.execution i.g i.n b p hb hp,PMF.map_bind] at carry
  simpa only [sample,packet,u,Tape.Prog.encodeTuple_cons,PMF.map_comp,Function.comp_def] using carry
theorem width (i : Config) (x z : List Bool) (hz : z∈((trial i).run x).support) : z.length=i.a+1 := by
  rw [trial,Machine.run_andThenLin,PMF.mem_support_bind_iff] at hz
  obtain ⟨u,_,hu⟩ := hz
  exact SigmaReplayFixedWidth.width _ _ u z hu
theorem kernel_run (i : Config) (w : List Bool) : (trial i).run w=(kernel i w).map (fun o => o.1::o.2) := by
  rw [kernel,PMF.map_comp]
  symm
  conv_rhs => rw [←PMF.map_id ((trial i).run w)]
  apply Probability.PMF.map_congr_on_support
  intro z hz
  have len := width i w z hz
  cases z <;> simp_all [SigmaReplayClosedQueue.read]
def stateLen (i : Config) := SigmaReplayLoop.length i.B (slot i) i.a
noncomputable def driver (i : Config) := (SigmaSessionInitTape.machine i.B (slot i) i.a).andThenLin
  ((routeN (stateLen i) [] (.framed .input)).M.andThenLin (SigmaReplayLoop.machine i.B (slot i) i.a i.K (trial i)))
theorem run (i : Config) (hp : 0 < i.B) (xs : List Row) (hb : xs.length=i.B) (hw : ∀ r∈xs,r.2.length=slot i) :
    (driver i).run (inp xs)=
      (iterate (step (slot i) i.a (kernel i)) i.K (SigmaSessionQueue.load i.B (slot i) i.a (selected xs))).map pack := by
  let s := SigmaSessionQueue.load i.B (slot i) i.a (selected xs)
  have fit := (SigmaSessionQueue.packed i.B (slot i) i.a (selected xs)
    (hb ▸ (List.length_filterMap_le .. : (selected xs).length≤xs.length))
    (by intro w h;obtain ⟨⟨b,v⟩,hr,e⟩ := List.mem_filterMap.mp h;cases b <;> simp at e;subst w;exact hw _ hr)).1
  have len : (pack s).length=stateLen i := by rw [pack,enc_len,SigmaReplayQueue.lengths fit];rfl
  rw [driver,Machine.run_andThenLin,SigmaSessionInitTape.law _ _ _ _ hb hw,PMF.pure_bind,Machine.run_andThenLin]
  have route := RSAHashWires.routing (stateLen i) [] (.framed .input) (pack s) len
  change (routeN _ _ _).M.run _=_ at route
  rw [route,PMF.pure_bind]
  have wid (w z) (hz : z∈(kernel i w).support) : z.2.length=i.a := by
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have le := width i w u hu
    cases u <;> simp_all [SigmaReplayClosedQueue.read]
  simpa only [eval,frame_id,SigmaReplayLoop.framed,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,List.append_nil] using
    SigmaReplayLoop.law i.B (slot i) i.a i.K (trial i) hp (kernel i) (kernel_run i) wid s fit
end Foundations.SigmaAdaptiveQueue
