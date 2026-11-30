import Definitions.Def_Foundations_TargetDigestLoss

/-! # Strong randomized hash-then-MAC forgery and two-stage TCR (Theorem 8.14) -/
namespace Foundations.SaltedDigestMAC
open Foundations.TargetDigestGame
open RandomizedDigestSign
open scoped BigOperators
variable {Q : ℕ} {R D : Type} [Fintype R] [Fintype D] [Nonempty R] [Nonempty D]
variable (A : R → Driver Q) (H : W → W → W) (S : R → Fin Q → W → W)
    (V : R → W → W → Bool) (salt : D → W)

noncomputable def outerWin (r : R) (v : Fin Q → D) : Prop :=
  let out := (A r).finish (history (A r) H (S r) (salt ∘ v) Q)
  V r (input H out.2.1 out.1) out.2.2 = true ∧
    ∀ i old k, row (A r) H (S r) (salt ∘ v) i = some (old,k) →
      (old,k,S r i (input H k old)) ≠ out

noncomputable def innerWin (r : R) (v : Fin Q → D) : Prop :=
  let out := (A r).finish (history (A r) H (S r) (salt ∘ v) Q)
  V r (input H out.2.1 out.1) out.2.2 = true ∧
    ∀ i old k, row (A r) H (S r) (salt ∘ v) i = some (old,k) →
      (input H k old,S r i (input H k old)) ≠ (input H out.2.1 out.1,out.2.2)

open Classical in
noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

theorem pointwise (r : R) (v : Fin Q → D) :
    bit (outerWin A H S V salt r v) ≤ bit (innerWin A H S V salt r v) +
      ∑ j, bit (hashWin (A r) H (S r) (salt ∘ v) j (salt (v j))) := by
  classical
  by_cases he : outerWin A H S V salt r v
  · by_cases hs : innerWin A H S V salt r v
    · simp [bit,he,hs]
    · have hh := he.1
      have hn : ¬ (∀ i old k, row (A r) H (S r) (salt ∘ v) i = some (old,k) →
          (input H k old,S r i (input H k old)) ≠
          (input H ((A r).finish (history (A r) H (S r) (salt ∘ v) Q)).2.1
             ((A r).finish (history (A r) H (S r) (salt ∘ v) Q)).1,
             ((A r).finish (history (A r) H (S r) (salt ∘ v) Q)).2.2)) := fun h => hs ⟨hh,h⟩
      push_neg at hn
      obtain ⟨j,old,k,hr,hpair⟩ := hn
      let out := (A r).finish (history (A r) H (S r) (salt ∘ v) Q)
      have hp : [k,H k old] = [out.2.1,H out.2.1 out.1] :=
        SigabaNeo.encodeTuple_injective (congrArg Prod.fst hpair)
      simp only [List.cons.injEq,and_true] at hp
      have ht : S r j (input H k old) = out.2.2 := congrArg Prod.snd hpair
      have hm : old ≠ out.1 := by
        intro e
        exact he.2 j old k hr (Prod.ext e (Prod.ext hp.1 ht))
      have hj := (hash_event (A r) H (S r) (salt ∘ v) j).2
        (show collision H out.2.1 out.1 _ from ⟨old,hp.1 ▸ hr,hm,hp.1 ▸ hp.2⟩)
      have hu := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => bit (hashWin (A r) H (S r) (salt ∘ v) i (salt (v i))))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change bit (hashWin (A r) H (S r) (salt ∘ v) j (salt (v j))) ≤ _ at hu
      have hb : bit (hashWin (A r) H (S r) (salt ∘ v) j (salt (v j))) = 1 := by unfold bit; exact if_pos hj
      rw [hb] at hu
      rw [show bit (outerWin A H S V salt r v) = 1 by simp [bit,he]]
      exact hu.trans (Nat.le_add_left ..)
  · simp [he,bit]

/-- An independent challenge sample (the first component of `z`) is passed to
the actual two-stage hash adversary. On the left and in the signature branch
that coordinate is unused. -/
theorem summed_loss :
    (∑ r, ∑ z : D × (Fin Q → D), bit (outerWin A H S V salt r z.2)) ≤
    (∑ r, ∑ z : D × (Fin Q → D), bit (innerWin A H S V salt r z.2)) +
    ∑ r, ∑ j, ∑ z : D × (Fin Q → D), bit (hashWin (A r) H (S r) (salt ∘ z.2) j (salt z.1)) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  calc _ ≤ ∑ z : D × (Fin Q → D), (bit (innerWin A H S V salt r z.2) +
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
    let real := ∑ r, ∑ z : D × (Fin Q → D), bit (outerWin A H S V salt r z.2)
    let sig := ∑ r, ∑ z : D × (Fin Q → D), bit (innerWin A H S V salt r z.2)
    let tcr := ∑ r, ∑ j, ∑ z : D × (Fin Q → D), bit (hashWin (A r) H (S r) (salt ∘ z.2) j (salt z.1))
    (real : ℚ)/den ≤ (sig : ℚ)/den + Q*((tcr : ℚ)/(Q*den)) := by
  intro den real sig tcr
  have hd : 0 < den := by dsimp [den]; positivity
  have hq : (Q:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  have h : (real : ℚ) ≤ (sig : ℚ)+tcr := by exact_mod_cast summed_loss A H S V salt
  calc (real : ℚ)/den ≤ ((sig : ℚ)+tcr)/den := div_le_div_of_nonneg_right h hd.le
       _ = _ := by field_simp

end Foundations.SaltedDigestMAC
