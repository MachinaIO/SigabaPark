import Definitions.Def_Foundations_GeneralLamportGame

/-! Concrete reduction for the compressed general Lamport scheme of Theorem
14.2 (p. 587). The probabilities average over independent finite adversary
coins and keys. The single-instance inverter also samples a slot and a
dummy table. The PRF distinguisher runs exactly the signature experiment
using the supplied oracle's values as its secret entries. -/
namespace Foundations.GeneralLamport
open scoped BigOperators
variable {M X Y R K : Type} {n : ℕ} [DecidableEq M] [DecidableEq Y]
def bit (b : Bool) : ℕ := if b then 1 else 0

/-- Both PRF worlds use the same verification, signing and forgery test. -/
def distinguish (P : M → Finset (Fin n)) (f : X → Y) (A : Attacker P X Y) (oracle : Fin n → X) :=
  valid P f A (Vector.ofFn oracle).get

theorem distinguish_eq (P : M → Finset (Fin n)) (f : X → Y) (A : Attacker P X Y) (o : Fin n → X) :
    distinguish P f A o = valid P f A o := by
  have h : (Vector.ofFn o).get = o := by funext i;change (Vector.ofFn o)[i.val] = _;simp
  rw [distinguish,h]

variable [Fintype X] [Fintype R] [Fintype K]
def keyed (P : M → Finset (Fin n)) (f : X → Y) (F : K → Fin n → X) (A : R → Attacker P X Y) : ℚ :=
  (∑ r : R, ∑ k : K, bit (valid P f (A r) (F k)) : ℕ) / ((Fintype.card R : ℚ)*Fintype.card K)

def ideal (P : M → Finset (Fin n)) (f : X → Y) (A : R → Attacker P X Y) : ℚ :=
  (∑ r : R, ∑ xs : Table n X, bit (distinguish P f (A r) xs) : ℕ) /
    ((Fintype.card R : ℚ)*Fintype.card (Table n X))

def prfAdv (P : M → Finset (Fin n)) (f : X → Y) (F : K → Fin n → X) (A : R → Attacker P X Y) : ℚ :=
  |(∑ r : R, ∑ k : K, bit (distinguish P f (A r) (F k)) : ℕ) / ((Fintype.card R : ℚ)*Fintype.card K)
     - ideal P f A|

def owAdv (P : M → Finset (Fin n)) (f : X → Y) (A : R → Attacker P X Y) : ℚ :=
  (∑ r : R, ∑ j : Fin n, ∑ z : X × Table n X, bit (wins f (f z.1) (invert P f (A r) (f z.1) z.2 j)) : ℕ) /
    ((Fintype.card R : ℚ)*n*Fintype.card X*Fintype.card (Table n X))

def hit (P : M → Finset (Fin n)) (f : X → Y) (A : Attacker P X Y) (xs : Table n X) (j : Fin n) :=
  if index P f A xs = some j then bit (valid P f A xs) else 0

theorem sum_hit (P : M → Finset (Fin n)) (hf : Free P) (hne : ∀ m, (P m).Nonempty) (f : X → Y)
    (A : Attacker P X Y) (xs : Table n X) : (∑ j : Fin n, hit P f A xs j) = bit (valid P f A xs) := by
  cases h : valid P f A xs with
  | false => simp [hit,h,bit]
  | true =>
    obtain ⟨i,hi⟩ := coverage P hf hne f A xs h
    simp [hit,h,hi,bit]

theorem count_le (P : M → Finset (Fin n)) (hf : Free P) (hne : ∀ m, (P m).Nonempty) (f : X → Y) (A : Attacker P X Y) :
    Fintype.card X * (∑ xs : Table n X, bit (valid P f A xs)) ≤
      ∑ j : Fin n, ∑ z : X × Table n X, bit (wins f (f z.1) (invert P f A (f z.1) z.2 j)) := by
  classical
  calc
    _ = ∑ z : X × Table n X, ∑ j : Fin n, hit P f A z.2 j := by simp [sum_hit P hf hne,Fintype.sum_prod_type]
    _ = ∑ j : Fin n, ∑ z : X × Table n X, hit P f A z.2 j := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ z : X × Table n X, hit P f A (Function.update z.2 j z.1) j := by
      apply Finset.sum_congr rfl
      intro j _
      exact ((RevealInversion.exchange (X := X) j).sum_comp (fun z => hit P f A z.2 j)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro z _
      unfold hit
      split
      next hi =>
        cases h : valid P f A (Function.update z.2 j z.1) with
        | false => simp [bit]
        | true => rw [plant P hf hne f A z.1 z.2 j h hi]
      next => exact Nat.zero_le _

theorem advantage_nonempty [Nonempty X] [Nonempty R] [NeZero n]
    (P : M → Finset (Fin n)) (hf : Free P) (hne : ∀ m, (P m).Nonempty) (f : X → Y) (F : K → Fin n → X)
    (A : R → Attacker P X Y) : keyed P f F A ≤ n * owAdv P f A + prfAdv P f F A := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (r : R) _ => count_le P hf hne f (A r))
  rw [← Finset.mul_sum] at h
  have hr : (0:ℚ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hx : (0:ℚ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hn : (0:ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : (0:ℚ) < Fintype.card (Table n X) := by exact_mod_cast Fintype.card_pos
  have bound : ideal P f A ≤ n * owAdv P f A := by
    unfold ideal owAdv
    simp only [distinguish_eq]
    field_simp
    rw [Nat.mul_comm] at h
    exact_mod_cast h
  have eq : prfAdv P f F A = |keyed P f F A - ideal P f A| := by simp [prfAdv,keyed,distinguish_eq]
  rw [eq]
  linarith [le_abs_self (keyed P f F A - ideal P f A)]

theorem advantage [Nontrivial M] [Nonempty X] [Nonempty R] [NeZero n]
    (P : M → Finset (Fin n)) (hf : Free P) (f : X → Y) (F : K → Fin n → X)
    (A : R → Attacker P X Y) : keyed P f F A ≤ n * owAdv P f A + prfAdv P f F A :=
  advantage_nonempty P hf (nonempty_of_free P hf) f F A

/-- On arbitrary message spaces the only exceptional code has an empty
codeword, and containment freedom forces all messages to coincide with it. -/
theorem dichotomy [Nonempty X] [Nonempty R] [NeZero n] (P : M → Finset (Fin n)) (hf : Free P)
    (f : X → Y) (F : K → Fin n → X) :
    (∃ m, P m = ∅ ∧ ∀ m', m' = m) ∨
      ∀ A : R → Attacker P X Y, keyed P f F A ≤ n * owAdv P f A + prfAdv P f F A := by
  classical
  by_cases h : ∀ m, (P m).Nonempty
  · exact Or.inr (advantage_nonempty P hf h f F)
  · push_neg at h
    obtain ⟨m,hm⟩ := h
    refine Or.inl ⟨m,hm,?_⟩
    intro m'
    by_contra hn
    exact hf m m' (Ne.symm hn) (by simp [hm])

end Foundations.GeneralLamport
