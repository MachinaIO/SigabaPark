import Definitions.Def_Foundations_TripleIdealCipherAlignment
import CslibFrontier.Foundations.Data.Nat.DescFactorial

/-! Relative coefficient for three-layer transcript completions. If the observed
incidence graph has c components and e edges on m=c+e vertices, using disjoint
private labels across all components costs at most the birthday term m(m-1)/(2n). -/
namespace Foundations.TripleIdealCipher.Coefficient
open Alignment
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

private theorem split_count {D : I → Type} [∀ i,Fintype (D i)] {C : Type} [Fintype C] :
    (Fintype.card X).descFactorial (Fintype.card C + ∑ i, Fintype.card (D i)) ≤
      Fintype.card (C ↪ X) * Fintype.card (Restrictions D X) := by
  classical
  let T := C ⊕ Sigma D
  let extract (f : T ↪ X) : (C ↪ X) × Restrictions D X :=
    (⟨fun c => f (.inl c),fun _ _ h => Sum.inl.inj (f.injective h)⟩,fun i =>
      ⟨fun v => f (.inr ⟨i,v⟩),fun _ _ h => by simpa using Sum.inr.inj (f.injective h)⟩)
  have inj : Function.Injective extract := by
    intro f g hh
    ext z
    cases z with
    | inl c => exact congrArg (fun y : (C ↪ X) × Restrictions D X => y.1 c) hh
    | inr z => exact congrArg (fun y : (C ↪ X) × Restrictions D X => y.2 z.1 z.2) hh
  have h := Fintype.card_le_of_injective extract inj
  simpa only [T,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_sigma] using h

private theorem ratio (n m : ℕ) (hn : 0<n) :
    (1 - (m*(m-1):ℕ)/(2*(n:ℝ)))*(n:ℝ)^m ≤ (n.descFactorial m : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := Nat.two_mul_pow_le_two_mul_descFactorial_add n (m+1)
    simp only [Nat.succ_sub_one] at h
    have h' : 2*(n:ℝ)^(m+1) ≤ 2*n.descFactorial (m+1)+((m:ℝ)+1)*m*n^m := by exact_mod_cast h
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp only [Nat.succ_sub_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    rw [pow_succ] at h'
    nlinarith [mul_le_mul_of_nonneg_right h' (le_of_lt (show 0<(n:ℝ) by positivity))]

theorem relative [Nonempty X] {D E : I → Type} [∀ i,Fintype (D i)] [∀ i,Fintype (E i)]
    {C : Type} [Fintype C] (sites : Restrictions D X) (part : Restrictions D C)
    (edgeSites : Restrictions E X) (covered : ∀ c, ∃ i v, part i v = c)
    (forest : (∑ i, Fintype.card (D i)) = Fintype.card C + ∑ i, Fintype.card (E i)) :
    let n : ℝ := Fintype.card X
    let m := ∑ i, Fintype.card (D i)
    let good := {s : Labels I X // ∀ i j (v : D i) (w : D j), part i v = part j w →
      edge s i j (sites i v) = sites j w}
    (1 - (m*(m-1):ℕ)/(2*n)) / Nat.card (Restrictions E X) ≤
      (Nat.card good : ℝ) / Nat.card (Labels I X) := by
  classical
  let m := ∑ i, Fintype.card (D i)
  let n := Fintype.card X
  let good := {s : Labels I X // ∀ i j (v : D i) (w : D j), part i v = part j w →
      edge s i j (sites i v) = sites j w}
  let A := Nat.card (Labels I X)
  let B := Nat.card good
  let e := Nat.card (Restrictions E X)
  haveI : Nonempty (Restrictions E X) := ⟨edgeSites⟩
  have hA : 0 < A := Nat.card_pos
  have he : 0 < e := Nat.card_pos
  have hn : 0 < n := Fintype.card_pos
  have hs : n.descFactorial m ≤ Nat.card (C ↪ X) * e := by
    dsimp [m,n,e];rw [forest];simpa only [Nat.card_eq_fintype_card] using
      (split_count (C := C) (D := E) (X := X))
  have emb : Nat.card (Restrictions D X) ≤ n^m := by
    let F (s : Restrictions D X) (v : Sigma D) := s v.1 v.2
    have inj : Function.Injective F := by
      intro s t hr;funext i; ext v;exact congrFun hr ⟨i,v⟩
    simpa [n,m,Fintype.card_sigma,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective F inj
  have comb : n.descFactorial m * A ≤ e * B * n^m := calc
    _ ≤ (Nat.card (C ↪ X)*e)*A := Nat.mul_le_mul_right A hs
    _ = e*(Nat.card (C ↪ X)*A) := by ring
    _ ≤ e*(B*Nat.card (Restrictions D X)) := Nat.mul_le_mul_left e (lower sites part covered)
    _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left e (Nat.mul_le_mul_left B emb)
  have realC : (n.descFactorial m:ℝ)*A ≤ e*B*(n:ℝ)^m := by exact_mod_cast comb
  change (1-(m*(m-1):ℕ)/(2*(n:ℝ)))/(e:ℝ) ≤ (B:ℝ)/A
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_right (a := (n:ℝ)^m) _ (by positivity)
  have hlow := mul_le_mul_of_nonneg_right (ratio n m hn) (Nat.cast_nonneg A)
  nlinarith only [hlow,realC]

end Foundations.TripleIdealCipher.Coefficient
