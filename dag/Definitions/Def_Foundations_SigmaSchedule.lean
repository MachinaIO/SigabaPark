import Definitions.Def_Foundations_SigmaReplay
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic

/-! # Finite challenge tapes for multi-extraction

Boneh–Shoup v0.6, Theorem 19.24. Fix all private coins. At position i the rerun
replaces just that challenge, preserving the public commitment and all earlier
replies. A uniform retry tape is prepared for each position. The first distinct
accepting challenge yields a witness by special soundness. A single global budget
limits the total number of replays even when every verifier accepts.
-/
namespace Foundations.SigmaSchedule
open scoped BigOperators
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]

noncomputable def avg {A : Type} [Fintype A] (f : A → ℝ) : ℝ := Finset.univ.expect f

theorem avg_congr {A : Type} [Fintype A] {f g : A → ℝ} (h : ∀ a,f a=g a) : avg f=avg g :=
  congrArg avg (funext h)

theorem avg_pair {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simpa only [avg,Finset.univ_product_univ] using Finset.expect_product Finset.univ Finset.univ f

theorem avg_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    avg (fun a => f (e a))=avg f := Fintype.expect_equiv e _ _ (fun _ => rfl)

theorem avg_const {A : Type} [Fintype A] [Nonempty A] (a : ℝ) : avg (fun _ : A => a)=a :=
  Fintype.expect_const a

theorem avg_mem (s : Finset C) (a : ℝ) :
    avg (fun c => if c∈s then a else 0) = ((s.card:ℝ)/Fintype.card C)*a := by
  classical
  simp [avg,Finset.expect,NNRat.smul_def,Finset.sum_ite_mem,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]

def retries (good : Finset C) : (k : ℕ) → (Fin k → C) → ℕ
  | 0,_ => 0
  | k+1,v => 1 + if v 0 ∈ good then 0 else retries good k (fun j => v j.succ)

theorem retries_le (s : Finset C) (k : ℕ) (v : Fin k → C) : retries s k v ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [retries]
    split
    · omega
    · have h := ih (fun j => v j.succ);omega

theorem waiting_eq (s : Finset C) (k : ℕ) :
    avg (fun v : Fin k → C => (retries s k v : ℝ)) = SigmaReplay.waiting (s.card/Fintype.card C) k := by
  induction k with
  | zero => simp [retries,SigmaReplay.waiting,avg_const]
  | succ k ih =>
    rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (k+1) => C)),avg_pair]
    calc
      _ = avg (fun c : C => 1+(if c∈sᶜ then SigmaReplay.waiting (s.card/Fintype.card C) k else 0)) := by
        apply avg_congr
        intro c
        by_cases h : c∈s
        · simp [Fin.consEquiv_apply,retries,h,avg_const]
        · simp only [Fin.consEquiv_apply,retries,Fin.cons_zero,Fin.cons_succ,h,ite_false,Finset.mem_compl,
            not_false_eq_true,ite_true,Nat.cast_add,Nat.cast_one]
          rw [avg,Finset.expect_add_distrib,← avg,← avg,avg_const,ih]
      _ = _ := by
        rw [avg,Finset.expect_add_distrib,← avg,← avg,avg_const,avg_mem,SigmaReplay.waiting]
        congr 2
        rw [Finset.card_compl,Nat.cast_sub s.card_le_univ]
        field_simp

/-- Rewinding a successful original draw requires a fresh success different from it. -/
def cost (s : Finset C) (k : ℕ) (old : C) (tape : Fin k → C) :=
  if old∈s then retries (s.erase old) k tape else 0

theorem local_mean (s : Finset C) (k : ℕ) (hk : k≤Fintype.card C) :
    avg (fun old : C => avg (fun tape => (cost s k old tape : ℝ))) ≤ 2 := by
  have nc : (0:ℝ)<Fintype.card C := by exact_mod_cast Fintype.card_pos
  let p : ℝ := ((s.card-1 : ℕ):ℝ)/Fintype.card C
  have eq : avg (fun old : C => avg (fun tape => (cost s k old tape : ℝ))) =
      (s.card/Fintype.card C : ℝ)*SigmaReplay.waiting p k := by
    rw [← avg_mem]
    apply avg_congr
    intro c
    by_cases h : c∈s
    · simp [cost,h,waiting_eq,p,Finset.card_erase_of_mem h]
    · simp [cost,h,avg_const]
  rw [eq]
  apply SigmaReplay.per_query _ _ Fintype.card_pos hk _ _ (by positivity) (div_nonneg (Nat.cast_nonneg _) nc.le)
  · apply (div_le_one nc).mpr
    exact_mod_cast (Nat.sub_le s.card 1).trans s.card_le_univ
  · change _ ≤ ((s.card-1 : ℕ):ℝ)/Fintype.card C
    rw [← sub_div,div_le_div_iff_of_pos_right nc]
    have h : (s.card:ℝ) ≤ ((s.card-1 : ℕ):ℝ)+1 := by exact_mod_cast (by omega : s.card≤s.card-1+1)
    linarith


section Coordinate
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
def swapAt (j : I) : (A × (I → A)) ≃ (A × (I → A)) where
  toFun v := (v.2 j,Function.update v.2 j v.1)
  invFun v := (v.2 j,Function.update v.2 j v.1)
  left_inv v := by simp
  right_inv v := by simp

theorem refresh (j : I) (f : (I → A) → ℝ) :
    avg f = avg (fun h => avg (fun a => f (Function.update h j a))) := by
  have e := avg_equiv (swapAt j) (fun v : A × (I → A) => f v.2)
  rw [avg_pair,avg_pair] at e
  simp only [swapAt,Equiv.coe_fn_mk,avg_const] at e
  rw [← e]
  exact Finset.expect_comm ..

theorem coordinate (j : I) (f : A → ℝ) : avg (fun h : I → A => f (h j)) = avg f := by
  rw [refresh j]
  simp only [Function.update_self,avg_const]
end Coordinate

variable {B K : ℕ}
def accepted (ok : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (j : Fin B) : Finset C :=
  Finset.univ.filter fun c => ok (Function.update h j c) j
def replays (ok : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (u : Fin B → Fin K → C) (j : Fin B) :=
  cost (accepted ok h j) K (h j) (u j)

theorem mean_row (ok : (Fin B → C) → Fin B → Bool) (j : Fin B) (hk : K≤Fintype.card C) :
    avg (fun p : (Fin B → C) × (Fin B → Fin K → C) => (replays ok p.1 p.2 j:ℝ)) ≤ 2 := by
  rw [avg_pair,refresh j]
  apply Finset.expect_le Finset.univ_nonempty
  intro h _
  calc
    _ = avg (fun old : C => avg (fun tape : Fin K → C => (cost (accepted ok h j) K old tape:ℝ))) := by
      apply avg_congr
      intro old
      simp only [replays,accepted,Function.update_self,Function.update_idem]
      exact coordinate (A:=Fin K → C) j (fun v => (cost (accepted ok h j) K old v : ℝ))
    _ ≤ 2 := local_mean _ _ hk

/-- If the reference schedule reaches the global replay cap, bound that event
directly under independent uniform initial challenges and retry tapes. -/
theorem global (ok : (Fin B → C) → Fin B → Bool) (hk : K≤Fintype.card C) (hp : 0<K)
    (θ : ℝ) (budget : (2:ℝ)*B ≤ K*θ) :
    avg (fun p : (Fin B → C) × (Fin B → Fin K → C) =>
      if K ≤ ∑ j,replays ok p.1 p.2 j then (1:ℝ) else 0) ≤ θ := by
  have e : avg (fun p : (Fin B → C) × (Fin B → Fin K → C) =>
      ∑ j, (replays ok p.1 p.2 j:ℝ)) ≤ 2*B := by
    rw [avg,Finset.expect_sum_comm]
    calc
      _ ≤ ∑ _j : Fin B, (2:ℝ) := Finset.sum_le_sum fun j _ => mean_row ok j hk
      _ = _ := by simp [mul_comm]
  have hpos : (0:ℝ)<K := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ hpos
  rw [avg,Finset.mul_expect]
  refine le_trans (Finset.expect_le_expect ?_) (e.trans budget)
  intro p _
  split
  next h => simpa using (show (K:ℝ)≤∑ j,(replays ok p.1 p.2 j:ℝ) by exact_mod_cast h)
  next => simp only [mul_zero];positivity

end Foundations.SigmaSchedule
