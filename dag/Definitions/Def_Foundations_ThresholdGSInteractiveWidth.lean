import Definitions.Def_Foundations_ThresholdGSProofWidth
import Definitions.Def_Foundations_ROMReachableReplay

/-! # Output-width obstruction with an arbitrary stateful proof-game oracle
An oracle can return an arbitrarily long word on an answer tape, but the
client still writes at most one output symbol per transition. The obstruction
therefore applies to clocked clients even when their oracle is unbounded. -/
namespace Foundations.ThresholdGSInteractiveWidth
open SigabaNeo Cslib ROM ThresholdGSROMCCA ROMReachableReplay
variable {G σ : Type} {q ops : ℕ}

theorem outputTest (M : Machine ops) (x : Word) (O : Host ops σ) (s : σ) :
    (M.runWith O x s).map (fun r => decide (r.1.length≤M.time))=PMF.pure true := by
  let inv := fun (_ : ℕ) (_ : σ) => True
  have c : Coupling M.time O O id id inv := by
    refine ⟨by simp [inv],?_⟩
    intro n st z _ _
    refine ⟨O z st,?_,?_,by simp [inv]⟩ <;> exact (PMF.map_id _).symm
  have e := session M x O O id id inv M.time c
    (fun w _ => PMF.pure (decide (w.length≤M.time))) (fun _ _ => PMF.pure true)
    (fun _ _ _ _ h => by simp [h]) s trivial le_rfl
  rw [PMF.bind_const] at e
  exact e

theorem noInteractiveBound (I : Suite G q) (a : ZMod q) (z : G × G × G) (H : Word → Word)
    (x : Word) (B : ℕ) :
    ∃ J : Suite G q, ∀ (M : Machine ops) (O : Host ops σ) (s : σ),M.cost≤B →
      (M.runWith O x s).map Prod.fst ≠ evalH H (J.prove a z) := by
  refine ⟨ThresholdGSProofWidth.padded I (B+1),?_⟩
  intro M O s cost eq
  have h := congrArg (PMF.map (fun w : Word => decide (w.length≤M.time))) eq
  rw [PMF.map_comp] at h
  change (M.runWith O x s).map (fun r => decide (r.1.length≤M.time)) =
    (PMF.pure (List.replicate (B+1) true)).map _ at h
  have small : M.time ≤ B := by unfold Machine.cost at cost;omega
  simp [outputTest,show ¬ B+1≤M.time by omega] at h
  have mem : true ∈ (PMF.pure false).support := by rw [←h];simp
  simpa using mem

end Foundations.ThresholdGSInteractiveWidth
