import Definitions.Def_Foundations_SigmaORView
import Definitions.Def_Foundations_SigmaMachineRewind

/-! # Forking an arbitrary two-stage prover on tape
The first machine emits a framed public prefix and private state. The second
takes the same two fields and a fresh challenge. Two independent continuations
run from the saved bytes, and a finisher consumes the pair of transcript packets.
Optional high zero bits widen the challenge in the serialized transcript. -/
namespace Foundations.SigmaProverFork
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires SigmaShares SigmaORView GQTape
abbrev W := List Bool
def extend (p : ℕ) (c : W) := c++List.replicate p false
def transcript (p : ℕ) (q c z : W) := q++MultiTapeTM.frame (extend p c)++MultiTapeTM.frame z
def transcriptWidth (p u h r : ℕ) := u+(2*(h+p)+1)+(2*r+1)
def invoke := tuple [.reg 1,.reg 2,.reg 0]
def emit (p : ℕ) := Expr.cat (.cat (.reg 2) (.framed (.cat (.reg 1) (.literal (List.replicate p false))))) (.framed (.reg 0))
noncomputable def continuation (p u v h r : ℕ) (M : Machine) :=
  seq (save [u,v] (.literal []) (coins h)) (seq (save [h,u,v] invoke (SigmaParallel.stage M))
    (route [r,h,u,v] (emit p)))
noncomputable def answers (p h : ℕ) (M : Machine) (q s : W) :=
  (uniformWord h).bind fun c => (M.run (encodeTuple [q,s,c])).map (transcript p q c)

theorem cont (p u v h r : ℕ) (M : Machine) (q s : W) (hu : q.length=u) (hv : s.length=v)
    (resp : ∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [q,s,c])).support,z.length=r) :
    (continuation p u v h r M).M.run (encodeTuple [q,s])=answers p h M q s := by
  have f := save_law [u,v] (.literal []) (coins h) [q,s] (by simp [*])
  simp only [eval,List.map_nil,coins_run] at f
  rw [continuation,ShamirRoot.seq,Machine.run_andThenLin,f,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro c hc
  have e := BitString.length_of_mem_support_uniformList hc
  have m := save_law [h,u,v] invoke (SigmaParallel.stage M) [c,q,s] (by simp [*])
  have arg : eval id (encodeTuple [c,q,s]) [c,q,s] invoke=encodeTuple [q,s,c] := by simp [invoke,eval]
  rw [arg] at m
  simp only [Function.comp_apply]
  rw [ShamirRoot.seq,Machine.run_andThenLin,m,PMF.bind_map,←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro z hz
  have rt := route_run [r,h,u,v] (emit p) [z,c,q,s] (by simp [resp c e z hz,e,hu,hv])
  simpa [emit,eval,transcript,extend,frame_id] using rt

theorem ans_width (p u h r : ℕ) (M : Machine) (q s : W) (hu : q.length=u)
    (resp : ∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [q,s,c])).support,z.length=r) :
    ∀ a∈(answers p h M q s).support,a.length=transcriptWidth p u h r := by
  intro a ha
  rw [answers,PMF.mem_support_bind_iff] at ha
  obtain ⟨c,hc,ha⟩ := ha
  rw [PMF.mem_support_map_iff] at ha
  obtain ⟨z,hz,rfl⟩ := ha
  have h := BitString.length_of_mem_support_uniformList hc
  simp [transcriptWidth,transcript,extend,hu,h,resp c h z hz,Nat.add_assoc]

noncomputable def twice (p u v h r : ℕ) (M : Machine) :=
  let n := limbs2 u v
  let l := transcriptWidth p u h r
  let Q := (continuation p u v h r M).M
  seq (route [u,v] (tuple [.input,.input])) (SigmaParallel.stage (SigmaParallel.parallel n n l l Q Q).M)

theorem run_twice (p u v h r : ℕ) (M : Machine) (q s : W) (hu : q.length=u) (hv : s.length=v)
    (resp : ∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [q,s,c])).support,z.length=r) :
    (twice p u v h r M).M.run (encodeTuple [q,s])=
      SigmaCompose.pair (answers p h M q s) (answers p h M q s) (fun a b => encodeTuple [a,b]) := by
  let x := encodeTuple [q,s]
  have rt := route_run [u,v] (tuple [.input,.input]) [q,s] (by simp [*])
  have dup : (route [u,v] (tuple [.input,.input])).M.run x=PMF.pure (encodeTuple [x,x]) := by simpa [x,eval] using rt
  have len : x.length=limbs2 u v := (len_report (q,s)).trans (by rw [hu,hv])
  have m := cont p u v h r M q s hu hv resp
  have a := ans_width p u h r M q s hu resp
  have f := SigmaParallel.run _ _ _ _ _ _ x x len len (m ▸ a) (m ▸ a)
  rw [twice,followed _ _ _ _ dup]
  simpa only [SigmaParallel.stage,x,m] using f

noncomputable def inverter (p u v h r : ℕ) (A M F : Machine) :=
  A.andThenLin ((twice p u v h r M).M.andThenLin F)
noncomputable def single (p h : ℕ) (A : PMF (W × W)) (M : Machine) (ok : W → Bool) :=
  A.bind fun a => (answers p h M a.1 a.2).map ok

theorem run_inverter (p u v h r : ℕ) (A M F : Machine) (x : W) (μ : PMF (W × W))
    (first : A.run x=μ.map report) (state : ∀ i∈μ.support,i.1.length=u ∧ i.2.length=v)
    (resp : ∀ i∈μ.support,∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [i.1,i.2,c])).support,z.length=r) :
    (inverter p u v h r A M F).run x = μ.bind fun i =>
      (answers p h M i.1 i.2).bind fun a => (answers p h M i.1 i.2).bind fun b => F.run (encodeTuple [a,b]) := by
  rw [inverter,Machine.run_andThenLin,first,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro i hi
  simp only [Function.comp_apply,report,Machine.run_andThenLin,run_twice _ _ _ _ _ _ _ _ (state i hi).1 (state i hi).2 (resp i hi),
    SigmaCompose.pair,PMF.bind_bind,PMF.bind_map]
  rfl
end Foundations.SigmaProverFork
