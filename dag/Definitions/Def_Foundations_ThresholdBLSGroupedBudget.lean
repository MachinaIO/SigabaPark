import Definitions.Def_Foundations_ThresholdBLSSelectedInstall
import Definitions.Def_Foundations_ThresholdBLSSelectedCosts
import Definitions.Def_Foundations_ThresholdBLSSelectedHost

/-! One width-polynomial bound for the two-stage grouped installer and its adaptive host,
including the public matrix lookup and the shared-loop kernel solver. -/
namespace Foundations.ThresholdBLSGroupedBudget
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing MerkleBounds ShamirRoot
open ThresholdBLSRowTape ThresholdBLSLinear ThresholdBLSSource ThresholdBLSChoiceKernel
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSSelectedArithmetic ThresholdBLSBudgetRules
variable {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (t : ι → ℕ)
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
def Costed (c : Cmd Inputs) := Poly z (fun i => (c.input (p i)).weight) ∧
  ∀ (L : ι → ℕ),Poly z L → Poly z (fun i => (c.stage (p i) (L i)).bound)
theorem read (n : ℕ) (h : n≤30) (r : Fin n) (s : Slot) : Costed (z:=z) p (ThresholdBLSChoiceKernel.read h r s) :=
  ⟨MerkleBounds.const _,fun L hL => read_cost h r L hL⟩
theorem dot (a b : Slot) (flag : Bool) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P))
    (hd : Poly z (fun i => (p i).cols)) (hr : Poly z (fun i => (p i).rows)) : Costed (z:=z) p (dotCmd a b flag) := by
  have hw := ThresholdBLSSelectedCosts.widthP (fun i => (p i).P) hp
  refine ⟨?_,fun _ _ => ThresholdBLSRuntimeMatrix.budget _ _ _ _ hw hr (hd.add (MerkleBounds.const 1))⟩
  change Poly z (fun i => (ThresholdBLSStackTape.fields [.get a,.cat (.get b) (.lit (toBits (width (p i)) _))]).weight)
  simp only [ThresholdBLSStackTape.fields,Term.weight,length_toBits,List.length_nil]
  polycost
theorem beforeCost (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P))
    (hd : Poly z (fun i => (p i).cols)) (hr : Poly z (fun i => (p i).rows)) (c : Cmd Inputs) (h : c∈before) : Costed (z:=z) p c := by
  simp only [before,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact read p .. 
  · exact dot p _ _ _ hp hd hr
  · exact ⟨MerkleBounds.const _,fun _ _ => ThresholdBLSSelectedCosts.narrow _ _ hp hr⟩
theorem afterCost (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P))
    (hd : Poly z (fun i => (p i).cols)) (hr : Poly z (fun i => (p i).rows)) (c : Cmd Inputs) (h : c∈after) : Costed (z:=z) p c := by
  simp only [after,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact dot p _ _ _ hp hd hr
  · exact ⟨MerkleBounds.const _,fun _ _ => ThresholdBLSSelectedCosts.commit _ _ hp hr⟩
  · exact ⟨MerkleBounds.const _,fun _ _ => ThresholdBLSSelectedCosts.compact _ _ hp hr⟩
theorem viewCost (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P)) (hn : Poly z (fun i => (p i).owners))
    (hr : Poly z (fun i => (p i).rows)) (c : Cmd Inputs) (h : c∈ThresholdBLSSelectedView.commands) : Costed (z:=z) p c := by
  simp only [ThresholdBLSSelectedView.commands,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact read p ..
  · refine ⟨MerkleBounds.const _,fun _ _ => Poly.of_le ?_ (fun i => ThresholdBLSRuntimeGroups.cost _ (p i).owners (p i).rows)⟩
    have hg := g2WidthP (fun i => (p i).P) hp
    unfold ThresholdBLSRuntimeGroups.space
    polycost
  · exact read p ..
  · refine ⟨MerkleBounds.const _,fun _ _ => Poly.of_le ?_ (fun i => ThresholdBLSHiddenGroupTape.cost _ (p i).owners (p i).rows)⟩
    have hk := kPoly (fun i => (p i).P) hp
    unfold ThresholdBLSHiddenGroupTape.space
    polycost
  · exact read p ..
  · exact read p ..
theorem install (A : ι → Adversary) (x : ι → W)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P)) (hn : Poly z (fun i => (p i).owners))
    (hd : Poly z (fun i => (p i).cols)) (hr : Poly z (fun i => (p i).rows)) (ht : Poly z t)
    (ha : Poly z (fun i => (A i).select.cost)) (hx : Poly z (fun i => (x i).length)) :
    Poly z (fun i => (ThresholdBLSSelectedInstall.machine (p i) (A i) (x i) (t i)).cost) := by
  obtain ⟨c,e,h⟩ := ThresholdBLSSelectTape.uniform
  have sel : Poly z (fun i => (ThresholdBLSSelectedInstall.selector (p i) (A i) (x i)).bound) :=
    ((MerkleBounds.const c).mul ((((ha.add hx).add (g2WidthP _ hp)).add (MerkleBounds.const 1)).pow e)).of_le
      (fun i => h (A i).select (x i) _)
  have prepare (B : ι → ℕ) (hB : Poly z B) : Poly z (fun i => (ThresholdBLSSelectedInstall.prepare (p i) (B i)).bound) := by
    apply series (a:=fun i => init (B i)) (b:=fun i => compile (p i) ThresholdBLSSelectedInstall.save (ThresholdBLSChoiceKernel.commands++before)) (init_cost _ hB)
    intro L hL;apply costAt _ _ _ _ _ hL
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact bounded p hp hn hd hr c h
    · exact beforeCost p hp hd hr c h
  have finish (B : ι → ℕ) (hB : Poly z B) : Poly z (fun i => (ThresholdBLSSelectedInstall.finish (p i) (B i)).bound) := by
    apply costAt _ _ _ _ _ hB
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact afterCost p hp hd hr c h
    · exact viewCost p hp hn hr c h
  have draw (B : ι → ℕ) (hB : Poly z B) : Poly z (fun i => (ThresholdBLSSelectedInstall.draw (p i) (t i) (B i)).bound) :=
    call_cost B (fun _ => .lit []) (fun i _ => closed (sample (t i) (p i))) hB (MerkleBounds.const _)
      (fun _ _ => ThresholdBLSSelectedCosts.sample _ _ _ hp hd ht)
  apply actual (s:=fun i => Cascade.PacketChain.chain (ThresholdBLSSelectedInstall.selector (p i) (A i) (x i))
    (ThresholdBLSSelectedInstall.selected (p i) (t i)))
  exact series sel (fun B hB => series (prepare B hB) (fun L hL => series (draw L hL) finish))
end Foundations.ThresholdBLSGroupedBudget
