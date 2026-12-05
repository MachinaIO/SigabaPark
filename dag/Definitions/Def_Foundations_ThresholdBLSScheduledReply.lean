import Definitions.Def_Foundations_ThresholdBLSChoiceKernel
import Definitions.Def_Foundations_ThresholdBLSHostBudget

/-! One adaptive signing processor obtains the owner schedule from private state.
The empty ordinary signing response disables the schedule, even for owners with no rows. -/
namespace Foundations.ThresholdBLSScheduledReply
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSLinear
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSChoiceKernel ThresholdBLSRowTape
open GlueP Cascade.PacketRoute Yao.PrepWriter
def record (c b schedule v : W) := encodeTuple [encodeTuple [c,schedule],b,v]
noncomputable def gate (B : ℕ) := route B [1,2] (blank 1 (lit []) (field B 2))
theorem gate_run (B : ℕ) (signature schedule : W) (h : (encodeTuple [signature,schedule]).length≤B) :
    (gate B).M.run (encodeTuple [signature,schedule])=PMF.pure (if signature=[] then [] else schedule) := by
  rw [gate,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have hs := (field_len _ schedule (.tail _ (.head _))).trans h
  simp [blank,field,lit,slice,env,ld,updApp,port,Function.update_apply,List.take_of_length_le hs]
noncomputable def gateCmd : Cmd Inputs := ⟨fun _ => fields [.get 0,.get 2],fun _ => gate⟩
noncomputable def flatCmd : Cmd Inputs := ⟨fun _ => fields [.get 6,fields [.get 4,.get 2,.lit []]],
  fun i L => closed (ThresholdBLSReply.machine i.P i.rows L)⟩
noncomputable def groupCmd : Cmd Inputs := ⟨fun _ => fields [.get 1,.get 0],fun i _ =>
  closed (ThresholdBLSRuntimeGroups.machine (2*g1Width i.P+1) i.owners i.rows)⟩
noncomputable def cmds : List (Cmd Inputs) := [read (n:=3) (by decide) 0 1,read (n:=2) (by decide) 0 0,
  read (n:=2) (by decide) 1 1,read (n:=3) (by decide) 1 4,read (n:=2) (by decide) 0 4,gateCmd,flatCmd,groupCmd]
noncomputable def machine (i : Inputs) (B : ℕ) := Cascade.PacketChain.chain (init B) (compile i (.get 0) cmds)

set_option maxHeartbeats 1600000 in
theorem pipeline (i : Inputs) (B : ℕ) (sig hash slope offset schedule v flat out : W)
    (fit : (encodeTuple [encodeTuple [sig,hash],record slope offset schedule v]).length≤B)
    (compute : ∀ L,(encodeTuple [sig,hash]).length≤L → (encodeTuple [slope,offset,[]]).length≤L →
      (ThresholdBLSReply.machine i.P i.rows L).run (encodeTuple [encodeTuple [sig,hash],encodeTuple [slope,offset,[]]])=PMF.pure flat)
    (render : (ThresholdBLSRuntimeGroups.machine (2*g1Width i.P+1) i.owners i.rows).run
      (encodeTuple [if sig=[] then [] else schedule,flat])=PMF.pure out) :
    (machine i B).M.run (encodeTuple [encodeTuple [sig,hash],record slope offset schedule v])=PMF.pure out := by
  apply Cascade.PacketChain.pure_chain _ _ _ _ (init_run B _ _ fit)
  intro bound
  let s := seed (encodeTuple [sig,hash]) (record slope offset schedule v)
  let header := encodeTuple [slope,schedule]
  let allow := if sig=[] then [] else schedule
  let t := push out (push flat (push allow (push sig (push offset (push schedule (push slope (push header s)))))))
  apply ThresholdBLSStackProgram.run i (.get 0) cmds s t _ (init B).bound bound
  apply Steps.cons (read_valid (n:=3) (by decide) 0 1 i _ ![header,offset,v] rfl)
  apply Steps.cons (read_valid (n:=2) (by decide) 0 0 i _ ![slope,schedule] rfl)
  apply Steps.cons (read_valid (n:=2) (by decide) 1 1 i _ ![slope,schedule] rfl)
  apply Steps.cons (read_valid (n:=3) (by decide) 1 4 i _ ![header,offset,v] rfl)
  apply Steps.cons (read_valid (n:=2) (by decide) 0 4 i _ ![sig,hash] rfl)
  apply Steps.cons (y:=allow)
  · intro L h;exact gate_run L sig schedule h
  apply Steps.cons (y:=flat)
  · intro L h
    change (encodeTuple [encodeTuple [sig,hash],encodeTuple [slope,offset,[]]]).length ≤ L at h
    exact compute L ((field_len _ _ (.head _)).trans h) ((field_len _ _ (.tail _ (.head _))).trans h)
  apply Steps.cons (y:=out)
  · intro _ _;exact render
  exact Steps.nil _
open MerkleBounds ThresholdBLSBudgetRules
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
set_option maxHeartbeats 1600000 in
theorem budget {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (b : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P)) (hn : Poly z (fun i => (p i).owners))
    (hr : Poly z (fun i => (p i).rows)) (hb : Poly z b) :
    Poly z (fun i => (machine (p i) (b i)).bound) := by
  apply series (a:=fun i => init (b i)) (b:=fun i => compile (p i) (.get 0) cmds) (init_cost _ hb)
  intro L hL
  apply costAt p cmds (.get 0) L _ hL
  intro c mem
  simp only [cmds,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨MerkleBounds.const _,fun L hL => ?_⟩
  · exact read_cost (n:=3) (by decide) 0 L hL
  · exact read_cost (n:=2) (by decide) 0 L hL
  · exact read_cost (n:=2) (by decide) 1 L hL
  · exact read_cost (n:=3) (by decide) 1 L hL
  · exact read_cost (n:=2) (by decide) 0 L hL
  · change Poly z (fun i => GGMHM.KM*(L i+2*(8*(L i+1)+2)+2*(1+(0+6*L i+5)+1)+2)^2)
    polycost
  · exact ThresholdBLSHostBudget.flatReply _ _ _ hp hr hL
  · apply Poly.of_le _ (fun i => ThresholdBLSRuntimeGroups.cost _ (p i).owners (p i).rows)
    have hg := g1WidthP (fun i => (p i).P) hp
    unfold ThresholdBLSRuntimeGroups.space
    polycost
end Foundations.ThresholdBLSScheduledReply
