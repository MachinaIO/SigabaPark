import Definitions.Def_Foundations_ThresholdBLSUnframe
import Definitions.Def_Foundations_ThresholdBLSGroupShares
import Definitions.Def_Foundations_ThresholdBLSGroupedBudget

/-! Translate the grouped singleton-row serialization into the Shamir source view while
preserving the private signing tapes and the original selector state. -/
namespace Foundations.ThresholdBLSFlatView
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot GlueP Yao.PrepWriter Cascade.PacketRoute
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSChoiceKernel ThresholdBLSLinear
noncomputable def enter (B : ℕ) := route B [1,2,3] (Yao.PrepWriter.tuple
  ([field B 1,field B 2,field B 3]++List.replicate 27 (lit [])))
def start (a b c : W) : State := Fin.cons a (Fin.cons b (Fin.cons c (fun _ => [])))
theorem entered (B : ℕ) (a b c : W) (h : (encodeTuple [a,b,c]).length≤B) :
    (enter B).M.run (encodeTuple [a,b,c])=PMF.pure (store (start a b c)) := by
  rw [enter,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have ha := (field_len [a,b,c] a (by simp)).trans h
  have hb := (field_len [a,b,c] b (by simp)).trans h
  have hc := (field_len [a,b,c] c (by simp)).trans h
  simp (config:={decide:=true}) [Yao.PrepWriter.value_tuple,store,start,List.ofFn_succ,List.ofFn_const,
    field,slice,env,port,ld,updApp,Function.update_apply,List.take_of_length_le ha,List.take_of_length_le hb,
    List.take_of_length_le hc,Yao.PrepWriter.lit]
noncomputable def strip : Cmd Unit := ⟨fun _ => .get 0, fun _ L => closed (ThresholdBLSUnframe.machine L)⟩
noncomputable def get (r : Fin 4) (s : Slot) : Cmd Unit := ⟨fun _ => .get s,fun _ => readField (n:=4) (by decide) r⟩
noncomputable def cmds : List (Cmd Unit) := [get 2 2,strip,get 3 4,strip,get 0 6,get 1 7]
def out := ThresholdBLSStackTape.fields [.get 6,.get 7,ThresholdBLSStackTape.fields [.get 1,.get 0,.get 4,.get 2]]
noncomputable def machine (B : ℕ) := Cascade.PacketChain.chain (enter B) (compile () out cmds)
theorem flat (xs : List W) : (xs.map (fun x => encodeTuple [x])).flatten=encodeTuple xs := by
  simpa only [encodeTuple_cons,encodeTuple_nil,List.append_nil] using ThresholdBLSGroupShares.frameList xs
theorem run (B : ℕ) (a b st pk : W) (ps ss : List W) (h : (encodeTuple [a,b,
    encodeTuple [st,pk,encodeTuple (ps.map fun y => encodeTuple [y]),encodeTuple (ss.map fun y => encodeTuple [y])]]).length≤B) :
    (machine B).M.run (encodeTuple [a,b,encodeTuple [st,pk,encodeTuple (ps.map fun y => encodeTuple [y]),
      encodeTuple (ss.map fun y => encodeTuple [y])]])=PMF.pure (encodeTuple [a,b,encodeTuple [st,pk,encodeTuple ps,encodeTuple ss]]) := by
  let p := encodeTuple (ps.map fun y => encodeTuple [y])
  let v := encodeTuple (ss.map fun y => encodeTuple [y])
  let fs : Fin 4 → W := ![st,pk,p,v]
  let u := start a b (encodeTuple [st,pk,p,v])
  let z := push pk (push st (push (encodeTuple ss) (push v (push (encodeTuple ps) (push p u)))))
  apply Cascade.PacketChain.pure_chain _ _ _ _ (entered B a b _ h)
  intro fit
  apply ThresholdBLSStackProgram.run () out cmds u z _ _ fit
  have readv (r : Fin 4) (k : Slot) (s : State) (eq : s k=encodeTuple (List.ofFn fs)) :
      Valid (get r k) () s (fs r) := by
    intro L hL
    change (readField (n:=4) (by decide) r L).M.run (s k)=_
    rw [eq];exact read_run _ r L fs (eq ▸ hL)
  apply Steps.cons (readv 2 2 _ rfl)
  apply Steps.cons (y:=encodeTuple ps)
  · intro L fit;exact (ThresholdBLSUnframe.law L _ fit).trans (congrArg PMF.pure (flat ps))
  apply Steps.cons (readv 3 4 _ rfl)
  apply Steps.cons (y:=encodeTuple ss)
  · intro L fit;exact (ThresholdBLSUnframe.law L _ fit).trans (congrArg PMF.pure (flat ss))
  apply Steps.cons (readv 0 6 _ rfl)
  apply Steps.cons (readv 1 7 _ rfl)
  exact Steps.nil _
open MerkleBounds ThresholdBLSBudgetRules
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
theorem stripCost {ι : Type} {z : ι → ℕ} (B : ι → ℕ) (hb : Poly z B) : Poly z (fun i => (ThresholdBLSUnframe.machine (B i)).cost) := by
  apply Poly.of_le _ (fun i => ThresholdBLSUnframe.cost (B i));polycost
theorem budget {ι : Type} {z : ι → ℕ} (B : ι → ℕ) (hb : Poly z B) : Poly z (fun i => (machine (B i)).bound) := by
  have en : Poly z (fun i => (enter (B i)).bound) := by
    unfold enter route
    change Poly z (fun i => GGMHM.KM*(B i+3*(8*(B i+1)+2)+2*((2*(0+6*B i+5)+1)+
      ((2*(0+6*B i+5)+1)+((2*(0+6*B i+5)+1)+(Yao.PrepWriter.tuple (List.replicate 27 (lit []))).bound)))+2)^2)
    polycost
  apply series (a:=fun i => enter (B i)) (b:=fun _ => compile () out cmds) en
  intro L hL
  have each (c : Cmd Unit) (mem : c∈cmds) : Poly z (fun _ => (c.input ()).weight) ∧
      ∀ k : ι → ℕ,Poly z k → Poly z (fun i => (c.stage () (k i)).bound) := by
    simp only [cmds,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨MerkleBounds.const _,fun K hK => ?_⟩
    · exact read_cost (n:=4) (by decide) 2 _ hK
    · exact stripCost _ hK
    · exact read_cost (n:=4) (by decide) 3 _ hK
    · exact stripCost _ hK
    · exact read_cost (n:=4) (by decide) 0 _ hK
    · exact read_cost (n:=4) (by decide) 1 _ hK
  suffices h : ∀ (cs : List (Cmd Unit)), (∀ c∈cs,Poly z (fun _ => (c.input ()).weight) ∧
      ∀ k : ι → ℕ,Poly z k → Poly z (fun i => (c.stage () (k i)).bound)) → ∀ k : ι → ℕ,Poly z k →
      Poly z (fun i => (compile () out cs (k i)).bound) by exact h cmds each L hL
  intro cs
  induction cs with
  | nil => intro _ k hk;exact project_cost k _ hk (MerkleBounds.const out.weight)
  | cons c cs ih =>
    intro all k hk
    apply series (call_cost k _ _ hk (all c (.head _)).1 (all c (.head _)).2)
    exact ih (fun c mem => all c (.tail _ mem))
end Foundations.ThresholdBLSFlatView
