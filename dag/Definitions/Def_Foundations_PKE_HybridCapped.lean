import Definitions.Def_Foundations_PKE_HybridLookup

/-!
# A bounded ciphertext history for the PKE hybrid relay

A compiler can refuse every call once its history has reached the adversary's
clock. This leaves the run unchanged, even if the logical handler can receive
more calls in isolation. The history bound holds for every step from a bounded
store, as required by forwarding inliners.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo Cslib

/-- Stop handling calls when the store contains `T` ciphertexts. -/
noncomputable def capped {σ : Type} (p : Params) (impl : Impl sig) (pk : List Bool)
    (j T : ℕ) (O : Fin 2 × List Bool → StateT σ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (History × σ) PMF (List Bool) := fun q s =>
  if s.1.length < T then handler p impl pk j O q s else PMF.pure ([], s)

theorem handler_growth {σ : Type} (p : Params) (impl : Impl sig) (pk : List Bool)
    (j : ℕ) (O : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (q : Fin 2 × List Bool) (s : History × σ)
    (r : List Bool × History × σ) (hr : r ∈ (handler p impl pk j O q s).support) :
    r.2.1 = s.1 ∨ r.2.1 = s.1 ++ [r.1] := by
  rcases s with ⟨cs, s⟩
  simp only [handler] at hr
  split at hr
  · split at hr
    · split at hr
      · rw [PMF.mem_support_map_iff] at hr; obtain ⟨x, _, rfl⟩ := hr; exact Or.inr rfl
      · obtain rfl : r = ([], cs, s) := by simpa using hr
        exact Or.inl rfl
    · split at hr
      · rw [PMF.mem_support_map_iff] at hr; obtain ⟨x, _, rfl⟩ := hr; exact Or.inr rfl
      · obtain rfl : r = ([], cs, s) := by simpa using hr
        exact Or.inl rfl
  · split at hr
    · obtain rfl : r = ([], cs, s) := by simpa using hr
      exact Or.inl rfl
    · rw [PMF.mem_support_map_iff] at hr; obtain ⟨x, _, rfl⟩ := hr; exact Or.inl rfl

theorem capped_length {σ : Type} (p : Params) (impl : Impl sig) (pk : List Bool)
    (j T : ℕ) (O : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (q : Fin 2 × List Bool) (s : History × σ) (hs : s.1.length ≤ T)
    (r : List Bool × History × σ) (hr : r ∈ (capped p impl pk j T O q s).support) :
    r.2.1.length ≤ T := by
  unfold capped at hr
  split at hr
  · rcases handler_growth p impl pk j O q s r hr with h | h <;> simp [h] <;> omega
  · obtain rfl : r = ([], s) := by simpa using hr
    exact hs

theorem run_capped {σ : Type} (p : Params) (impl : Impl sig) (pk : List Bool)
    (j : ℕ) (O : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (A : Machine 2) (x : List Bool) (s : σ) :
    A.runWith (capped p impl pk j A.time O) x ([], s) =
      A.runWith (handler p impl pk j O) x ([], s) := by
  symm
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
  apply runWith_congr_budget (handler p impl pk j O) _
    (fun t => t.1.length) A.time _ _ (hb.of_le (fun _ => le_rfl)) ([], s) (by simp)
  · intro q t ht; simp [capped, ht]
  · intro q t r hr
    rcases handler_growth p impl pk j O q t r hr with h | h <;> simp [h]

end Foundations.PKE.HybridRelay
