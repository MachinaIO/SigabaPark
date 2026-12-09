import Definitions.Def_Foundations_CramerShoup_RedJointCost
import Definitions.Def_Foundations_CramerShoup_RedCommitRoutine

/-! # A common polynomial budget for the four reduction initializers

The DDH, KDF and AE routines use one local machine. The TCR initializer uses
two machines separated by its commitment query. The tape padding is the largest
input-machine tape count, so its exponential contribution is covered as well.
-/
namespace Foundations.CSM.InitBudget
open SigabaNeo Cslib EtMR
variable (C : CramerShoup.Comp)

noncomputable def families : List (CramerShoup.Comp → ℕ → Machine) :=
  [ddhInit,kdfInit,cipherInit,prepareCommit,fun C _ => finishCommit C]

noncomputable def parts (C : CramerShoup.Comp) (t : ℕ) : List Machine := families.map (fun f => f C t)

noncomputable def tapes (t : ℕ) := ((parts C t).map Machine.tapes).foldr max 0

noncomputable def budget (t : ℕ) := 4*nn C+4+((parts C t).map Machine.cost).sum

private theorem tape_bound (ms : List Machine) :
    3^((ms.map Machine.tapes).foldr max 0) ≤ 1+(ms.map Machine.cost).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons,List.foldr_cons,List.sum_cons]
    rcases le_total m.tapes ((ms.map Machine.tapes).foldr max 0) with h|h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; have := EtMR.pow_tapes_le m; omega

theorem padded (t : ℕ) : 3^(tapes C t) ≤ budget C t := by
  have := tape_bound (parts C t)
  unfold tapes budget; omega

private def Poly (f : CramerShoup.Comp → ℕ → ℕ) :=
  ∃ k d : ℕ, ∀ C t, f C t ≤ k*X C t^d

private theorem add (f g : CramerShoup.Comp → ℕ → ℕ) (hf : Poly f) (hg : Poly g) :
    Poly (fun C t => f C t + g C t) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a+c,max b d,fun C t => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((ha C t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_X C t) (le_max_left ..))))
    ((hc C t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_X C t) (le_max_right ..))))

private theorem table (fs : List (CramerShoup.Comp → ℕ → Machine)) (hf : ∀ f ∈ fs, Bounded f) :
    Poly (fun C t => ((fs.map (fun f => (f C t).cost)).sum)) := by
  induction fs with
  | nil => exact ⟨0,0,fun _ _ => by simp⟩
  | cons f fs ih =>
    exact add (fun C t => (f C t).cost) (fun C t => (fs.map (fun g => (g C t).cost)).sum)
      (hf f (by simp)) (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

private theorem families_poly (f g h i j : CramerShoup.Comp → ℕ → Machine)
    (hf : Bounded f) (hg : Bounded g) (hh : Bounded h) (hi : Bounded i) (hj : Bounded j) :
    Poly (fun C t => 4*nn C+4+(([f,g,h,i,j].map (fun a => a C t)).map Machine.cost).sum) := by
  have hfs : ∀ a ∈ [f,g,h,i,j], Bounded a := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> assumption
  have h₀ : Poly (fun C _ => 4*nn C+4) := by
    refine ⟨131076,1,fun C t => ?_⟩
    have := nn_le C t; have := one_le_X C t; simp only [pow_one]; omega
  simp only [List.map_map,Function.comp_def]
  exact add _ _ h₀ (table _ hfs)

theorem uniform : ∃ K d : ℕ, ∀ C t, budget C t ≤ K*X C t^d :=
  families_poly ddhInit kdfInit cipherInit prepareCommit (fun C _ => finishCommit C)
    bounded_ddhInit bounded_kdfInit bounded_cipherInit bounded_prepareCommit bounded_finishCommit

theorem member (t : ℕ) (M : Machine) (hm : M ∈ parts C t) :
    M.cost ≤ ((parts C t).map Machine.cost).sum := List.single_le_sum (by simp) _ (List.mem_map_of_mem hm)

theorem local_init {ops : ℕ} (t L : ℕ) (Mc M : Machine) (hm : M ∈ parts C t) (ht : M.tapes ≤ Mc.tapes)
    (hL : L ≤ nn C) :
    let B := budget C t
    let R := LocalRoutine.routine C ops Mc M ht L B true
    R.time ≤ 1000000*B^2 ∧ Fintype.card R.State ≤ 1000000*B^2 := by
  have hc := member C t M hm
  apply RedJointCost.local_bound <;> unfold budget <;> omega

theorem tcr_init (t : ℕ) (Mc : Machine) (h₁ : (prepareCommit C t).tapes ≤ Mc.tapes)
    (h₂ : (finishCommit C).tapes ≤ Mc.tapes) :
    let B := budget C t
    let R := ExchangeRoutine.routine C (0 : Fin 1) Mc (prepareCommit C t) (finishCommit C) h₁ h₂
      0 C.pH.keyLen B true
    R.time ≤ 1000000*B^2 ∧ Fintype.card R.State ≤ 1000000*B^2 := by
  have hM := member C t (prepareCommit C t) (by simp [parts,families])
  have hN := member C t (finishCommit C) (by simp [parts,families])
  apply RedJointCost.exchange <;> unfold budget <;> omega

theorem commitment (t : ℕ) (Mc : Machine) (h₁ : (prepareCommit C t).tapes ≤ Mc.tapes)
    (h₂ : (finishCommit C).tapes ≤ Mc.tapes) :
    let B := 2*budget C t
    let R := CommitRoutine.init C Mc t h₁ h₂
    R.time ≤ 1000000*B^2 ∧ Fintype.card R.State ≤ 1000000*B^2 := by
  have hM := member C t (prepareCommit C t) (by simp [parts,families])
  have hN := member C t (finishCommit C) (by simp [parts,families])
  have htM := EtMR.time_le_cost (prepareCommit C t)
  have htN := EtMR.time_le_cost (finishCommit C)
  unfold CommitRoutine.init
  apply RedJointCost.exchange <;> simp only [budget,CommitRoutine.budget] <;> omega

end Foundations.CSM.InitBudget
