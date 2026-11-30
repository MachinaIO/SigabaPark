import Definitions.Def_Foundations_PKEHeaderDriver
import Definitions.Def_Foundations_PKEHeaderLogMachine

/-! Cutting off the persistent replay state at the actual adversary clock
preserves both experiments and bounds the storage of the two indices. -/
namespace Foundations.PKE.HeaderDriver
open SigabaNeo Cslib HeaderRelay AuthenticatedHeader HeaderReplay

noncomputable def capped {S : Type} (p : Params) (D T : ℕ)
    (O : Fin 2 × Word → StateT S PMF Word) (single : Bool) :
    Fin 2 × Word → StateT (Log × S) PMF Word := fun q s =>
  if s.1.length<T then handler p D O single q s else PMF.pure ([],s)

theorem growth {S : Type} (p : Params) (D : ℕ) (O : Fin 2 × Word → StateT S PMF Word)
    (single : Bool) (q : Fin 2 × Word) (s : Log × S) (r)
    (hr : r∈(handler p D O single q s).support) :
    r.2.1=s.1 ∨ ∃ d, d.length=D ∧ r.2.1=s.1++[(r.1,d)] := by
  unfold handler at hr
  split at hr
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr;cases hr;exact Or.inl rfl
    · split at hr
      · rw [PMF.mem_support_pure_iff] at hr;cases hr;exact Or.inl rfl
      · next m v d ha =>
          obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          exact Or.inr ⟨d,(admissible p D ha).2.2.2,rfl⟩
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr;cases hr;exact Or.inl rfl
    · split at hr
      · rw [PMF.mem_support_pure_iff] at hr;cases hr;exact Or.inl rfl
      · split at hr
        · rw [PMF.mem_support_pure_iff] at hr;cases hr;exact Or.inl rfl
        · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          exact Or.inl rfl

theorem capped_run {S : Type} (p : Params) (D : ℕ) (O : Fin 2 × Word → StateT S PMF Word)
    (single : Bool) (A : Machine 2) (x : Word) (s : S) :
    A.runWith (capped p D A.time O single) x ([],s) = A.runWith (handler p D O single) x ([],s) := by
  symm
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
  apply runWith_congr_budget (handler p D O single) _ (fun t => t.1.length) A.time _ _
    (hb.of_le (fun _ => le_rfl)) ([],s) (by simp)
  · intro q t ht; simp [capped,ht]
  · intro q t r hr
    obtain hh | ⟨_,_,hh⟩ := growth p D O single q t r hr <;> simp [hh]

def bounded (D T C : ℕ) (L : Log) := L.length≤T ∧ ∀ z∈L,z.1.length≤C ∧ z.2.length=D

theorem cap_preserves {S : Type} (p : Params) (D T C : ℕ) (O : Fin 2 × Word → StateT S PMF Word)
    (single : Bool) (hO : ∀ w s,∀ a∈(O (encOp,w) s).support,a.1.length≤C)
    (q : Fin 2 × Word) (s : Log × S) (hs : bounded D T C s.1) (r)
    (hr : r∈(capped p D T O single q s).support) : bounded D T C r.2.1 := by
  unfold capped at hr
  split at hr
  · next h =>
    by_cases he : q.1=encOp
    · simp only [handler,he,if_true] at hr
      split at hr
      · rw [PMF.mem_support_pure_iff] at hr;exact hr ▸ hs
      · split at hr
        · rw [PMF.mem_support_pure_iff] at hr;exact hr ▸ hs
        · next m v d ha =>
          obtain ⟨a,hh,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          refine ⟨by simp;omega,?_⟩
          intro z hz
          rcases List.mem_append.mp hz with hz|hz
          · exact hs.2 z hz
          · obtain rfl := List.mem_singleton.mp hz
            exact ⟨hO _ _ _ hh,(admissible p D ha).2.2.2⟩
    · simp only [handler,he,if_false] at hr
      split at hr
      · rw [PMF.mem_support_pure_iff] at hr;exact hr ▸ hs
      · split at hr
        · rw [PMF.mem_support_pure_iff] at hr;exact hr ▸ hs
        · split at hr
          · rw [PMF.mem_support_pure_iff] at hr;exact hr ▸ hs
          · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;exact hs
  · rw [PMF.mem_support_pure_iff] at hr;exact hr ▸ hs

end Foundations.PKE.HeaderDriver
