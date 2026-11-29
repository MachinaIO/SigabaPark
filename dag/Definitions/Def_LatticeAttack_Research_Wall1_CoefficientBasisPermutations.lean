import Definitions.Def_LatticeAttack_Research_Wall1_SlackCoefficientCover
import Mathlib.Data.Fintype.Perm

/-! Reindexing a reconstruction basis preserves its actual coefficient family. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset AffineCoefficientPartition RawPrefixOccupancy CenteredPrefixOccupancy
open scoped Classical

def permuteEncoding {h r : ℕ} (p : CoefficientEncoding h r) (σ : Equiv.Perm (Fin r)) :
    CoefficientEncoding h r :=
  (σ.toEmbedding.trans p.1, fun i j ↦ p.2 i (σ j))

theorem permuteEncoding_injective {h r : ℕ} (p : CoefficientEncoding h r) :
    Function.Injective (permuteEncoding p) := by
  intro σ τ he
  apply Equiv.ext
  intro j
  apply p.1.injective
  exact congrArg (fun q : CoefficientEncoding h r ↦ q.1 j) he

theorem permuteEncoding_mem {h r : ℕ} (p : CoefficientEncoding h r)
    (hp : p ∈ admissibleEncodings h r) (σ : Equiv.Perm (Fin r)) :
    permuteEncoding p σ ∈ admissibleEncodings h r := by
  obtain ⟨hi,hn,hb⟩ := (mem_filter.mp hp).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_, ?_, ?_⟩
  · intro i j he
    apply hi
    funext k
    have H := congrFun he (σ.symm k)
    simpa [permuteEncoding] using H
  · intro i
    change (∑ j, p.2 i (σ j)) = 1
    rw [Equiv.sum_comp σ]
    exact hn i
  · intro j
    funext k
    change p.2 (p.1 (σ j)) (σ k) = (Pi.single j (1 : ZMod 3329) : Fin r → ZMod 3329) k
    rw [hb]
    simp [Pi.single_apply, σ.injective.eq_iff]

theorem permuteEncoding_reconstructs {h r : ℕ} (p : CoefficientEncoding h r)
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : reconstructs p.1 p.2 e) (σ : Equiv.Perm (Fin r)) :
    reconstructs (permuteEncoding p σ).1 (permuteEncoding p σ).2 e := by
  intro l i
  change _ = ∑ j, p.2 i (σ j) *
    (rawFullVector (e (p.1 (σ j))).val l : ZMod 3329)
  rw [Equiv.sum_comp σ (fun j ↦ p.2 i j *
    (rawFullVector (e (p.1 j)).val l : ZMod 3329))]
  exact he l i

/-- Every tuple has at least r! distinct admissible reconstruction encodings. -/
theorem reconstruction_encoding_count_ge_factorial {h r : ℕ}
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : e ∈ slackRankFamily h r) :
    r.factorial ≤ ((admissibleEncodings h r).filter
      (fun p ↦ reconstructs p.1 p.2 e)).card := by
  obtain ⟨a,c,hi,hn,hb,hrec⟩ := slack_rank_exists_reconstruction e he
  let p : CoefficientEncoding h r := (a,c)
  have hp : p ∈ admissibleEncodings h r := mem_filter.mpr ⟨mem_univ _,hi,hn,hb⟩
  let f (σ : Equiv.Perm (Fin r)) :
      (admissibleEncodings h r).filter (fun q ↦ reconstructs q.1 q.2 e) :=
    ⟨permuteEncoding p σ, mem_filter.mpr
      ⟨permuteEncoding_mem p hp σ, permuteEncoding_reconstructs p e hrec σ⟩⟩
  have hf : Function.Injective f := by
    intro σ τ H
    exact permuteEncoding_injective p (congrArg Subtype.val H)
  have H := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_perm, Fintype.card_fin, Fintype.card_coe] using H

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.reconstruction_encoding_count_ge_factorial
