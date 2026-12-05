import Definitions.Def_Foundations_ShannonSecrecy

open SigabaNeo Foundations Foundations.ShannonSecrecy

theorem solution (G : Type) [AddGroup G] [Fintype G] :
    (∀ k m : G, -k + (k + m) = m) ∧ Perfect (encryptLaw (fun k m : G => k + m)) := by
  classical
  refine ⟨fun k m => neg_add_cancel_left k m, (key_count_iff _).2 (fun c => ⟨1, fun m => ?_⟩)⟩
  have hf : fiber (fun k m : G => k + m) m c = {c - m} := by
    ext k
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [eq_sub_iff_add_eq]
    exact eq_comm
  simp [hf]
