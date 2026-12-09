import Definitions.Def_Foundations_ThresholdBLSMaskedShape
import Definitions.Def_Foundations_ThresholdBLSStackProgram

/-! One physical prefix selects the matrix from the original choice, expands its
coalition, masks the capped rectangle, and computes the direction on tape. -/
namespace Foundations.ThresholdBLSChoiceKernel
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSSource ThresholdBLSLinear
open ThresholdBLSSelection ThresholdSpanTape ThresholdBLSStackTape ThresholdBLSStackProgram
structure Inputs where
  P : Certified.Params
  owners : ℕ
  cols : ℕ
  rows : ℕ
  counts : (n d : ℕ) → Fin n → ℕ
  mat : (n d : ℕ) → Row (counts n d) → Linear P.val.q d
noncomputable def closed (m : Machine) : Stage := ⟨m,m.cost,le_rfl⟩
noncomputable def lookup : Cmd Inputs := ⟨fun _ => .get 0,fun i B =>
  closed (ThresholdBLSShapePacket.machine i.counts i.mat (CurveField.W i.P.val.q) i.owners i.cols i.rows B)⟩
noncomputable def read {n : ℕ} (hn : n≤30) (r : Fin n) (s : Slot) : Cmd Inputs :=
  ⟨fun _ => .get s,fun _ => readField hn r⟩
noncomputable def bitmap : Cmd Inputs := ⟨fun _ => fields [.get 2,.get 0],
  fun i _ => closed (ThresholdBLSOwnerMask.machine i.owners i.rows)⟩
noncomputable def pad : Cmd Inputs := ⟨fun _ => .get 0,fun i _ => ThresholdBLSPadMask.machine i.rows⟩
noncomputable def solver : Cmd Inputs := ⟨fun _ => fields [.get 0,.get 3],
  fun i _ => closed (ThresholdBLSDenseFilter.machine i.P.val.q i.cols i.rows)⟩
noncomputable def commands : List (Cmd Inputs) := [lookup,read (n:=2) (by decide) 0 0,
  read (n:=2) (by decide) 1 1,read (n:=4) (by decide) 2 3,bitmap,pad,solver]
def ns (i : Inputs) (c : Choice) := List.ofFn (i.counts c.n c.d)
noncomputable def dense (i : Inputs) (c : Choice) := ThresholdBLSKernelLayout.dense (CurveField.W i.P.val.q)
  (ThresholdBLSShapePacket.matrix i.counts i.mat c.n c.d i.cols i.rows)
def sched (i : Inputs) (c : Choice) := ThresholdBLSRuntimeGroups.schedule (ns i c)
def rejected (i : Inputs) (c : Choice) := ThresholdBLSMaskedShape.rows i.counts c.n c.d c.coalition
def padded (i : Inputs) (c : Choice) := ThresholdBLSPadMask.padded i.rows (rejected i c)
noncomputable def ready (i : Inputs) (c : Choice) (pk dir : W) := push dir (push (padded i c) (push (rejected i c)
  (push c.bits (push (dense i c) (push (sched i c) (push (encodeTuple [sched i c,dense i c]) (seed c.word pk)))))))

theorem choiceBits (c : Choice) (hb : c.bits.length=c.n) :
    List.ofFn (fun j => decide (j∈c.coalition))=c.bits := by
  apply List.ext_getElem
  · simp [hb]
  · intro j h1 h2
    simp [Choice.coalition,List.getElem?_eq_getElem h2]

theorem read_valid {n : ℕ} (hn : n≤30) (r : Fin n) (k : Slot) (i : Inputs) (s : State)
    (v : Fin n → W) (h : s k=encodeTuple (List.ofFn v)) :
    Valid (read hn r k) i s (v r) := by
  intro L hL
  change (readField hn r L).M.run (s k)=_
  rw [h]
  exact read_run hn r L v (h ▸ hL)

theorem steps (i : Inputs) (c : Choice) (pk : W) (hn : c.n ≤ i.owners) (hd : c.d ≤ i.cols)
    (hr : (ns i c).sum ≤ i.rows) (hb : c.bits.length=c.n)
    (deny : ¬ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition)) :
    ∃ u : Fin i.cols → F i.P, Steps i commands (seed c.word pk) (ready i c pk (ThresholdSpanSolverStep.output true u)) ∧
      ∀ j : Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,ThresholdBLSRectangularKernel.restrict hd u)=0 := by
  obtain ⟨u,sol,good⟩ := ThresholdBLSMaskedShape.canonical i.counts i.mat c.coalition deny hd hr
  refine ⟨u,?_,good⟩
  apply Steps.cons (y:=encodeTuple [sched i c,dense i c])
  · intro L fit
    exact (ThresholdBLSShapePacket.run i.counts i.mat _ _ _ _ L c hn hd fit).trans (by
      simp only [ThresholdBLSShapePacket.packet,show (List.ofFn (i.counts c.n c.d)).sum ≤ i.rows from hr,ite_true,dense,sched,ns])
  apply Steps.cons (y:=sched i c) (read_valid _ _ _ i _ ![sched i c,dense i c] rfl)
  apply Steps.cons (y:=dense i c) (read_valid _ _ _ i _ ![sched i c,dense i c] rfl)
  apply Steps.cons (y:=c.bits) (read_valid _ _ _ i _ ![List.replicate c.n true,List.replicate c.d true,c.bits,c.state] rfl)
  apply Steps.cons (y:=rejected i c)
  · intro L _
    change (ThresholdBLSOwnerMask.machine i.owners i.rows).run (encodeTuple [sched i c,c.bits])=_
    rw [←choiceBits c hb]
    exact ThresholdBLSMaskedShape.expanded i.counts c.coalition hn hr
  apply Steps.cons (y:=padded i c)
  · intro L _
    apply ThresholdBLSPadMask.run
    change (rejected i c).length ≤ i.rows
    simpa [rejected,ThresholdBLSMaskedShape.rows,ThresholdBLSGroupReply.length_order,ns] using hr
  apply Steps.cons (y:=ThresholdSpanSolverStep.output true u)
  · intro L _;exact sol
  exact Steps.nil _
noncomputable def machine (i : Inputs) (B : ℕ) := Cascade.PacketChain.chain (init B) (compile i (.get 0) commands)
theorem run (i : Inputs) (c : Choice) (pk : W) (B : ℕ) (fit : (encodeTuple [c.word,pk]).length≤B)
    (hn : c.n ≤ i.owners) (hd : c.d ≤ i.cols) (hr : (ns i c).sum ≤ i.rows) (hb : c.bits.length=c.n)
    (deny : ¬ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition)) :
    ∃ u : Fin i.cols → F i.P,(machine i B).M.run (encodeTuple [c.word,pk])=PMF.pure (ThresholdSpanSolverStep.output true u) ∧
      ∀ j : Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,ThresholdBLSRectangularKernel.restrict hd u)=0 := by
  obtain ⟨u,h,ok⟩ := steps i c pk hn hd hr hb deny
  exact ⟨u,Cascade.PacketChain.pure_chain _ _ _ _ (init_run B c.word pk fit) (fun f =>
    ThresholdBLSStackProgram.run i (.get 0) commands _ _ h _ f),ok⟩

open MerkleBounds ThresholdBLSBudgetRules
theorem costAt {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (cs : List (Cmd Inputs)) (out : Term) (b : ι → ℕ)
    (hy : ∀ c∈cs, Poly z (fun i => (c.input (p i)).weight) ∧ ∀ L : ι → ℕ,Poly z L →
      Poly z (fun i => (c.stage (p i) (L i)).bound)) (hb : Poly z b) :
    Poly z (fun i => (compile (p i) out cs (b i)).bound) := by
  induction cs generalizing b with
  | nil => exact project_cost b _ hb (MerkleBounds.const out.weight)
  | cons c cs ih =>
    apply series (call_cost b _ _ hb (hy c (.head _)).1 (hy c (.head _)).2)
    exact fun L hL => ih L (fun c hc => hy c (.tail _ hc)) hL

local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
theorem bounded {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P))
    (hn : Poly z (fun i => (p i).owners)) (hd : Poly z (fun i => (p i).cols)) (hr : Poly z (fun i => (p i).rows))
    (c : Cmd Inputs) (mem : c∈commands) : Poly z (fun i => (c.input (p i)).weight) ∧
      ∀ L : ι → ℕ,Poly z L → Poly z (fun i => (c.stage (p i) (L i)).bound) := by
  have hk := kPoly (fun i => (p i).P) hp
  have hq : Poly z (fun i => (p i).P.val.q.size) := hk.of_le (fun i => Nat.size_le.2 Nat.lt_log2_self)
  have hw := hq.add (MerkleBounds.const 1)
  simp only [commands,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨MerkleBounds.const _,fun L hL => ?_⟩
  · apply Poly.of_le _ (fun i => ThresholdBLSShapePacket.cost (p i).counts (p i).mat _ _ _ _ _)
    unfold ThresholdBLSShapePacket.cap CurveField.W AdditivePad.width
    polycost
  · exact read_cost _ _ L hL
  · exact read_cost _ _ L hL
  · exact read_cost _ _ L hL
  · apply Poly.of_le _ (fun i => ThresholdBLSOwnerMask.cost (p i).owners (p i).rows)
    unfold ThresholdBLSOwnerMask.cap
    polycost
  · exact GQCost.wire hr hr
  · exact ThresholdBLSDenseFilter.budget _ _ _ hq hd hr

def size (i : Inputs) := ThresholdBLSScalarBudget.size i.P+i.owners+i.cols+i.rows
theorem budget : ∃ C e : ℕ,∀ (i : Inputs) (B : ℕ),(machine i B).bound≤C*(size i+B+1)^e := by
  let z := fun j : Inputs × ℕ => size j.1+j.2
  have hb : Poly z Prod.snd := linear (by intro j;unfold z;omega)
  have hp : Poly z (fun j => ThresholdBLSScalarBudget.size j.1.P) := linear (by intro j;unfold z size;omega)
  have hn : Poly z (fun j => j.1.owners) := linear (by intro j;unfold z size;omega)
  have hd : Poly z (fun j => j.1.cols) := linear (by intro j;unfold z size;omega)
  have hr : Poly z (fun j => j.1.rows) := linear (by intro j;unfold z size;omega)
  have hm : Poly z (fun j => (machine j.1 j.2).bound) :=
    series (init_cost _ hb) (fun L hL => costAt Prod.fst commands (.get 0) L (bounded Prod.fst hp hn hd hr) hL)
  obtain ⟨c,e,h⟩ := hm
  exact ⟨c,e,fun i B => h (i,B)⟩
end Foundations.ThresholdBLSChoiceKernel
