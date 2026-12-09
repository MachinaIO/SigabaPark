import Definitions.Def_Foundations_BLSInlineCost
import Definitions.Def_Foundations_BLSChallengeInstall
import Definitions.Def_Foundations_BLSVerifyMachine
import Definitions.Def_Foundations_LamportPostU

/-! # End-to-end native driver for a BLS reduction with local ports
Setup consumes the challenge. A fetch port supplies the forger input, alongside
the public service ports. Terminal processing consumes both the raw forgery
and the state left by the final adaptive query. -/
namespace Foundations.BLSClosedDriver
open SigabaNeo SigabaNeo.Inline Cslib ShamirRoot MerkleBounds
open BLSInline (W)
variable {ops : ℕ}

structure Stages (ops : ℕ) where
  setup : Machine
  ports : Fin (ops+1) → Machine
  finish : Machine
  readLen : ℕ
  stateLen : ℕ
  replyLen : ℕ

def config (r : Stages ops) : BLSInline.Config := ⟨_,r.ports,r.stateLen,r.replyLen⟩
noncomputable def core (r : Stages ops) (A : Machine ops) :=
  BLSInline.machine (config r) (QFetchU.machine [] r.readLen A)
noncomputable def machine (r : Stages ops) (A : Machine ops) : Machine :=
  let M := core r A
  r.setup.andThenLin (M.andThenLin ((LamportPostU.unpack M.time).andThenLin r.finish))

theorem law {S : Type} (r : Stages ops) (A : Machine ops) (w : W) (D : PMF S)
    (E : S → W) (ok : S → Prop) (O : Fin (ops+1) × W → StateT S PMF W)
    (init : r.setup.run w = D.map E) (initOK : ∀ s∈D.support,ok s)
    (cap : ∀ s, ok s → (E s).length≤r.stateLen)
    (localLaw : ∀ o q s, q.length≤(QFetchU.machine [] r.readLen A).time → ok s →
      (r.ports o).run (encodeTuple [q,E s])=(O (o,q) s).map (fun z => encodeTuple [z.1,E z.2]))
    (stable : ∀ o q s, q.length≤(QFetchU.machine [] r.readLen A).time → ok s →
      ∀ z ∈ (O (o,q) s).support,ok z.2 ∧ z.1.length≤r.replyLen)
    (readable : ∀ s∈D.support,∀ z∈(O (Fin.last ops,[]) s).support,z.1.length≤r.readLen) :
    (machine r A).run w =
      D.bind fun s => (O (Fin.last ops,[]) s).bind fun init =>
        (A.runWith (fun q => O (q.1.castSucc,q.2)) init.1 init.2).bind fun z =>
          r.finish.run (encodeTuple [z.1,E z.2]) := by
  unfold machine
  rw [Machine.run_andThenLin,init,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  have h := BLSInline.run (config r) (QFetchU.machine [] r.readLen A) O E ok cap localLaw stable s (initOK s hs)
  have fetch := QFetchU.machine_law (x:=[]) [] r.readLen O A s (readable s hs)
  have coreLaw : (core r A).run (E s) = _ := h.trans
    (congrArg (PMF.map (fun z : W × S => pairOut z.1 (E z.2))) fetch)
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin,coreLaw,PMF.bind_map,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have mem : pairOut z.1 (E z.2) ∈ ((core r A).run (E s)).support := by
    rw [coreLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨z,(PMF.mem_support_bind_iff ..).mpr ⟨a,ha,hz⟩,rfl⟩
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin,LamportPostU.unpack_run _ _ _ (MLoop.length_le_time_of_mem_run _ _ _ mem),PMF.pure_bind]

structure Arg where
  ports : ℕ
  few : ports≤3
  stages : Stages ports
  A : Machine ports

def size (i : Arg) := i.A.cost+i.stages.setup.cost+i.stages.finish.cost+i.stages.readLen+i.stages.stateLen+
  i.stages.replyLen+∑ j,(i.stages.ports j).cost
abbrev P := Poly size
theorem total : ∃ K d : ℕ,∀ i : Arg,(machine i.stages i.A).cost ≤ K*(size i+1)^d := by
  have hs : P (fun i => i.stages.setup.cost) := linear (by intro i;unfold size;omega)
  have hf : P (fun i => i.stages.finish.cost) := linear (by intro i;unfold size;omega)
  have ha : P (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have hr : P (fun i => i.stages.readLen) := linear (by intro i;unfold size;omega)
  have he : P (fun i => i.stages.stateLen) := linear (by intro i;unfold size;omega)
  have hl : P (fun i => i.stages.replyLen) := linear (by intro i;unfold size;omega)
  have hp : P (fun i => ∑ j,(i.stages.ports j).cost) := linear (by intro i;unfold size;omega)
  have hq : P (fun i => QFetchU.factor i.ports 0 i.stages.readLen) := by
    unfold QFetchU.factor;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have hd := (hq.mul ha).of_le (fun i => QFetchU.machine_cost [] i.stages.readLen i.A)
  let args := fun i : Arg => BLSInlineCost.Args.mk (config i.stages) (QFetchU.machine [] i.stages.readLen i.A)
    (by have := i.few;change i.ports+1≤4;omega) (Fin.last _)
  have span : P (fun i => BLSInlineCost.size (args i)) := ((hd.add he).add hl).add hp
  obtain ⟨k,d,hk⟩ := BLSInlineCost.uniform
  have hc : P (fun i => (core i.stages i.A).cost) := ((const k).mul ((span.add (const 1)).pow d)).of_le
    (fun i => hk (args i))
  have ht := hc.of_le (fun i => (core i.stages i.A).time_le_cost)
  have hu : P (fun i => (LamportPostU.unpack (core i.stages i.A).time).cost) := by
    refine Poly.of_le (z:=size) (g:=fun i : Arg => GGMHM.KM*((core i.stages i.A).time+(4*(core i.stages i.A).time+1)+(11*(core i.stages i.A).time+1)+(4*(core i.stages i.A).time+1)+2*(5*(core i.stages i.A).time+2)+2)^2) ?_ (fun i => LamportPostU.unpack_cost _)
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have seqP {f g : Arg → Machine} (a : P (fun i => (f i).cost)) (b : P (fun i => (g i).cost)) :
      P (fun i => ((f i).andThenLin (g i)).cost) :=
    (((const 500000).mul a).mul b).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  exact seqP hs (seqP hc (seqP hu hf))

end Foundations.BLSClosedDriver
