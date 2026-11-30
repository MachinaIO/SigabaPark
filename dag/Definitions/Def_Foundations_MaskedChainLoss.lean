import Definitions.Def_Foundations_MaskedChainCollisionGame

/-! # The two-stage TCR game for masked domain extension
The first-stage target uses an independently sampled vector z and a uniform
slot. The base hash key enters only at the second stage, which inverts the
dyadic key permutation before running the original adversary. -/
namespace Foundations.MaskedChainPlant
variable {A M D B R : Type} [AddCommGroup D] [DecidableEq D] [DecidableEq M]
variable {d L : ℕ} (hl : L < 2^(d+1)) (P : Padding A M) (H : B → D × M → D) (iv : D)
variable (first : R → A) (second : R → B → Key (Fin (d+1)) D → A)
def recode (b : B) (a : A) (i : Fin L) : Equiv.Perm (Key (Fin (d+1)) D) :=
  let p := build (tag d) (P.data a) (d+1) 0 (i.val+1)
  have hp := plan (tag d) (P.data a) (d := d+1) (off := 0) (j := i.val+1) (dvd_zero _) (Nat.succ_pos _)
      (lt_of_le_of_lt i.isLt hl) (fun x hx y hy e => by
        simpa [tag,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using congrArg Fin.val e)
  p.perm (H b) hp.1 (fun _ => iv) (fun _ _ _ _ => rfl)

theorem programmed (b : B) (a : A) (i : Fin L) (k : Key (Fin (d+1)) D) :
    recode hl P H iv b a i k (tag d (level (i.val+1))) =
      (inp (H b) k iv (P.data a) (i.val+1)).1 := by
  have hp := plan (tag d) (P.data a) (d := d+1) (off := 0) (j := i.val+1) (dvd_zero _) (Nat.succ_pos _)
      (lt_of_le_of_lt i.isLt hl) (fun x hx y hy e => by
        simpa [tag,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using congrArg Fin.val e)
  let p := build (tag d) (P.data a) (d+1) 0 (i.val+1)
  have h := p.law (H b) hp.1 (fun _ => iv) (fun _ _ _ _ => rfl) k
  simpa [p,hp.2.1,hp.2.2,target,recode,inp,lastRaw,state] using h

def outer (r : R) (b : B) (k : Key (Fin (d+1)) D) :=
  let a := first r
  let c := second r b k
  a ≠ c ∧ state (H b) k iv (P.data a) (P.len a) = state (H b) k iv (P.data c) (P.len c)

def committed (r : R) (i : Fin L) (z : Key (Fin (d+1)) D) :=
  (z (tag d (level (i.val+1))), P.data (first r) (i.val+1))

def extracted (r : R) (i : Fin L) (z : Key (Fin (d+1)) D) (b : B) :=
  let k := (recode hl P H iv b (first r) i).symm z
  rival P (H b) k iv (second r b k) (committed P first r i z)

open Classical in
noncomputable def score (s : Prop) : ℕ := if s then 1 else 0

theorem slot (r : R) (b : B) (k : Key (Fin (d+1)) D)
    (fit : P.len (first r) ≤ L) (win : outer P H iv first second r b k) :
    ∃ i : Fin L, (extracted hl P H iv first second r i (recode hl P H iv b (first r) i k) b).isSome := by
  obtain ⟨j,hj,hs,hit⟩ := finds P (H b) k iv _ _ win.1 win.2
  let i : Fin L := ⟨j-1,by omega⟩
  have he : i.val+1 = j := by dsimp [i]; omega
  simp only [extracted,Equiv.symm_apply_apply,committed,programmed]
  refine ⟨i,?_⟩
  simpa only [he,inp] using hit

variable [Fintype D] [Fintype R] [Fintype B]
theorem count_bound (fit : ∀ r, P.len (first r) ≤ L) :
    (∑ r, ∑ b, ∑ k : Key (Fin (d+1)) D, score (outer P H iv first second r b k)) ≤
    ∑ r, ∑ b, ∑ i : Fin L, ∑ z : Key (Fin (d+1)) D,
      score ((extracted hl P H iv first second r i z b).isSome = true) := by
  classical
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun b _ => ?_
  calc _ ≤ ∑ k : Key (Fin (d+1)) D, ∑ i : Fin L,
            score ((extracted hl P H iv first second r i (recode hl P H iv b (first r) i k) b).isSome = true) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases ho : outer P H iv first second r b k
          · obtain ⟨i,hi⟩ := slot hl P H iv first second r b k (fit r) ho
            refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
            simp [score,ho,hi]
          · simp [score,ho]
       _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (recode hl P H iv b (first r) i)
            (fun z => score ((extracted hl P H iv first second r i z b).isSome = true))

theorem advantage [Nonempty R] [Nonempty B] (nL : 0<L) (fit : ∀ r, P.len (first r) ≤ L) :
    let den : ℚ := Fintype.card R * Fintype.card B * Fintype.card (Key (Fin (d+1)) D)
    let real := ∑ r, ∑ b, ∑ k : Key (Fin (d+1)) D, score (outer P H iv first second r b k)
    let tcr := ∑ r, ∑ b, ∑ i : Fin L, ∑ z : Key (Fin (d+1)) D,
      score ((extracted hl P H iv first second r i z b).isSome = true)
    (real : ℚ)/den ≤ L*((tcr : ℚ)/(L*den)) := by
  intro den real tcr
  have hd : 0 < den := by dsimp [den]; positivity
  have hL : (L:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt nL
  calc _ ≤ (tcr:ℚ)/den := div_le_div_of_nonneg_right (by exact_mod_cast count_bound hl P H iv first second fit) hd.le
       _ = _ := by field_simp
end Foundations.MaskedChainPlant
