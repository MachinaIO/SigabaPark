import Definitions.Def_Foundations_TargetDigestGame
import Definitions.Def_Foundations_RevealInversion

/-! # Concrete transcript bound for the randomized hash-then-sign hop

The finite experiment samples the salts independently and allows correlated
signing and adversary coins within its auxiliary random tape. The signature
branch verifies the forgery on a fresh encoded base input. The target branch
selects a slot independently and commits before receiving its salt. -/
namespace Foundations.TargetDigestGame
open RandomizedDigestSign
open scoped BigOperators
variable {Q : ℕ} {R D : Type} [Fintype R] [Fintype D] [Nonempty R] [Nonempty D]
variable (A : R → Driver Q) (H : W → W → W) (S : R → Fin Q → W → W)
    (V : R → W → W → Bool) (salt : D → W)

noncomputable def realEvent (r : R) (v : Fin Q → D) : Prop :=
  let out := (A r).finish (history (A r) H (S r) (salt ∘ v) Q)
  V r (input H out.2.1 out.1) out.2.2 = true ∧
    ∀ i old k, row (A r) H (S r) (salt ∘ v) i = some (old,k) → old ≠ out.1

noncomputable def sigEvent (r : R) (v : Fin Q → D) : Prop :=
  let out := (A r).finish (history (A r) H (S r) (salt ∘ v) Q)
  V r (input H out.2.1 out.1) out.2.2 = true ∧
    fresh H out.2.1 out.1 (row (A r) H (S r) (salt ∘ v))

open Classical in
noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

theorem pointwise (r : R) (v : Fin Q → D) :
    bit (realEvent A H S V salt r v) ≤ bit (sigEvent A H S V salt r v) +
      ∑ j, bit (hashWin (A r) H (S r) (salt ∘ v) j (salt (v j))) := by
  classical
  by_cases he : realEvent A H S V salt r v
  · rcases split (A r) H (S r) (salt ∘ v) he.2 with h | ⟨j,hj⟩
    · have hs : sigEvent A H S V salt r v := ⟨he.1,h⟩
      simp [bit,he,hs]
    · have hu := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => bit (hashWin (A r) H (S r) (salt ∘ v) i (salt (v i))))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change bit (hashWin (A r) H (S r) (salt ∘ v) j (salt (v j))) ≤ _ at hu
      have hb : bit (hashWin (A r) H (S r) (salt ∘ v) j (salt (v j))) = 1 := by unfold bit; exact if_pos hj
      rw [hb] at hu
      rw [show bit (realEvent A H S V salt r v) = 1 by simp [bit,he]]
      exact hu.trans (Nat.le_add_left ..)
  · simp [he,bit]

theorem planting (r : R) (j : Fin Q) (z : D × (Fin Q → D)) :
    hashWin (A r) H (S r) (salt ∘ z.2) j (salt z.1) ↔
    hashWin (A r) H (S r) (salt ∘ (RevealInversion.exchange j z).2) j
      (salt ((RevealInversion.exchange j z).2 j)) := by
  have he : salt ∘ (RevealInversion.exchange j z).2 = Function.update (salt ∘ z.2) j (salt z.1) := by
    funext i; by_cases h : i = j <;> simp [RevealInversion.exchange,Function.comp_def,Function.update_apply,h]
  have hj : (RevealInversion.exchange j z).2 j = z.1 := by simp [RevealInversion.exchange]
  simp only [hashWin,he,hj,Function.update_idem,commit]

/-- An independent challenge sample (the first component of `z`) is passed to
the actual two-stage hash adversary. On the left and in the signature branch
that coordinate is unused. -/
theorem summed_loss :
    (∑ r, ∑ z : D × (Fin Q → D), bit (realEvent A H S V salt r z.2)) ≤
    (∑ r, ∑ z : D × (Fin Q → D), bit (sigEvent A H S V salt r z.2)) +
    ∑ r, ∑ j, ∑ z : D × (Fin Q → D), bit (hashWin (A r) H (S r) (salt ∘ z.2) j (salt z.1)) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  calc _ ≤ ∑ z : D × (Fin Q → D), (bit (sigEvent A H S V salt r z.2) +
             ∑ j, bit (hashWin (A r) H (S r) (salt ∘ z.2) j (salt (z.2 j)))) :=
            Finset.sum_le_sum (fun z _ => pointwise A H S V salt r z.2)
       _ = _ := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            symm
            calc _ = ∑ z : D × (Fin Q → D), bit (hashWin (A r) H (S r)
                       (salt ∘ (RevealInversion.exchange j z).2) j
                       (salt ((RevealInversion.exchange j z).2 j))) :=
                     Finset.sum_congr rfl (fun z _ => congrArg bit (propext (planting A H S salt r j z)))
                 _ = _ := (RevealInversion.exchange j).sum_comp (fun z : D × (Fin Q → D) =>
                       bit (hashWin (A r) H (S r) (salt ∘ z.2) j (salt (z.2 j))))

/-- With `Q > 0`, the two-stage attack samples a uniform slot. This gives
the factor `Q` in (13.2). With no signing queries the direct signature
branch already covers every successful forgery. -/
theorem advantage (hQ : 0 < Q) :
    let den : ℚ := Fintype.card R * Fintype.card D * Fintype.card (Fin Q → D)
    let real := ∑ r, ∑ z : D × (Fin Q → D), bit (realEvent A H S V salt r z.2)
    let sig := ∑ r, ∑ z : D × (Fin Q → D), bit (sigEvent A H S V salt r z.2)
    let tcr := ∑ r, ∑ j, ∑ z : D × (Fin Q → D), bit (hashWin (A r) H (S r) (salt ∘ z.2) j (salt z.1))
    (real : ℚ)/den ≤ (sig : ℚ)/den + Q*((tcr : ℚ)/(Q*den)) := by
  intro den real sig tcr
  have hd : 0 < den := by dsimp [den]; positivity
  have hq : (Q:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  have h : (real : ℚ) ≤ (sig : ℚ)+tcr := by exact_mod_cast summed_loss A H S V salt
  calc (real : ℚ)/den ≤ ((sig : ℚ)+tcr)/den := div_le_div_of_nonneg_right h hd.le
       _ = _ := by field_simp

end Foundations.TargetDigestGame
