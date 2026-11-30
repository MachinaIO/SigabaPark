import Definitions.Def_Foundations_ThresholdFormulaSharing
import Definitions.Def_Foundations_PrimeShamirTapeSchemes

/-! Boneh–Shoup Theorem 22.16, p. 983. Direct compilation of a threshold
formula into field rows. Every gate allocates threshold minus one fresh
coordinates. A leaf's row has a coefficient in a gate column exactly when
the gate occurs on its path. -/
namespace Foundations.ThresholdFormulaMatrix
open ThresholdFormulaSharing PrimeShamirTapeSchemes
variable {I : Type}

def Col : {d : ℕ} → Formula I d → Type
  | 0,_ => Empty
  | _+1,f => Fin f.2.1.val ⊕ (Σ i : Fin f.1, Col (f.2.2 i))

instance colFinite : {d : ℕ} → (f : Formula I d) → Fintype (Col f)
  | 0,_ => inferInstanceAs (Fintype Empty)
  | _+1,f => by
    letI (i : Fin f.1) := colFinite (f.2.2 i)
    exact inferInstanceAs (Fintype (Fin f.2.1.val ⊕ (Σ i : Fin f.1, Col (f.2.2 i))))

variable {q : ℕ} [Fact q.Prime]

def entry : {d : ℕ} → (f : Formula I d) → Leaf f → Col f → ZMod q
  | 0,_,_,z => Empty.elim z
  | _+1,f,j,.inl z => (PrimeShamir.point j.1 : ZMod q)^(z.val+1)
  | _+1,f,j,.inr ⟨i,c⟩ =>
    if h : i=j.1 then entry (f.2.2 j.1) j.2 (h ▸ c) else 0

def eval {d : ℕ} (f : Formula I d) (a : ZMod q) (r : Col f → ZMod q) (j : Leaf f) :=
  a+∑ z,entry f j z*r z

theorem gate_eval {d : ℕ} (f : Formula I (d+1)) (a : ZMod q) (r : Col f → ZMod q)
    (i : Fin f.1) (j : Leaf (f.2.2 i)) :
    eval f a r ⟨i,j⟩ = eval (f.2.2 i)
      (a+∑ z : Fin f.2.1.val, (PrimeShamir.point i)^(z.val+1)*r (.inl z))
      (fun c => r (.inr ⟨i,c⟩)) j := by
  classical
  unfold eval
  change a+(∑ z : Fin f.2.1.val ⊕ (Σ t : Fin f.1, Col (f.2.2 t)), _) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,← add_assoc]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [entry]
  · intro k _ h; simp [entry,h]
  · simp

theorem dim : {d : ℕ} → (f : Formula I d) → Fintype.card (Col f)+1 ≤ Fintype.card (Leaf f)
  | 0,_ => by change Fintype.card Empty+1≤Fintype.card Unit; simp
  | _+1,f => by
    change Fintype.card (Fin f.2.1.val ⊕ (Σ i : Fin f.1, Col (f.2.2 i)))+1 ≤
      Fintype.card (Σ i : Fin f.1, Leaf (f.2.2 i))
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => dim (f.2.2 i))
    rw [Finset.sum_add_distrib] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    have := f.2.1.isLt; omega

theorem gate_polynomial (b : ℕ) (a : ZMod q) (r : Fin b → ZMod q) :
    ∃ p ∈ Polynomial.degreeLT (ZMod q) (b+1), p.eval 0=a ∧
      ∀ x, p.eval x=a+∑ z : Fin b, x^(z.val+1)*r z := by
  let p := Polynomial.C a + ∑ j : Fin b, Polynomial.monomial (j.val+1) (r j)
  refine ⟨p,Polynomial.mem_degreeLT.mpr ?_,?_,?_⟩
  · apply lt_of_le_of_lt (Polynomial.degree_add_le ..)
    apply max_lt
    · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.zero_lt_succ b)
    · apply lt_of_le_of_lt (Polynomial.degree_sum_le ..)
      apply lt_of_le_of_lt (b := (b : WithBot ℕ))
      · apply Finset.sup_le; intro j _; exact (Polynomial.degree_monomial_le _ _).trans (by exact_mod_cast j.isLt)
      · exact_mod_cast Nat.lt_succ_self b
  · simp [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  · intro x; simp [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial,mul_comm]

theorem coefficients_of_degree (b : ℕ) (p : Polynomial (ZMod q))
    (h : p∈Polynomial.degreeLT (ZMod q) (b+1)) (x : ZMod q) :
    p.eval x=p.eval 0+∑ z : Fin b,x^(z.val+1)*p.coeff (z.val+1) := by
  by_cases hz : p=0
  · simp [hz]
  have hd := Polynomial.mem_degreeLT.mp h
  rw [Polynomial.degree_eq_natDegree hz,Nat.cast_lt] at hd
  rw [Polynomial.eval_eq_sum_range' hd,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp [Polynomial.coeff_zero_eq_eval_zero,mul_comm]

theorem represents : {d : ℕ} → (f : Formula I d) → ∀ (a : ZMod q) (w : Leaf f → ZMod q),
    (a,w) ∈ code f ↔ ∃ r : Col f → ZMod q, ∀ j, w j=eval f a r j
  | 0,f,a,w => by
    letI : IsEmpty (Col (d := 0) f) := inferInstanceAs (IsEmpty Empty)
    change w ()=a ↔ _
    constructor
    · intro h; exact ⟨fun z => Empty.elim z,fun j => by cases j; simpa [eval] using h⟩
    · rintro ⟨r,hr⟩; simpa [eval] using hr ()
  | d+1,f,a,w => by
    change (∃ p ∈ Polynomial.degreeLT _ _, p.eval 0=a ∧ ∀ i,
      (p.eval (PrimeShamir.point i),fun j => w ⟨i,j⟩) ∈ code (f.2.2 i)) ↔ _
    constructor
    · rintro ⟨p,hp,h0,h⟩
      choose r hr using fun i => (represents (f.2.2 i) _ _).mp (h i)
      let tail : Col f → ZMod q := Sum.elim (fun z => p.coeff (z.val+1)) (fun z => r z.1 z.2)
      refine ⟨tail,?_⟩
      rintro ⟨i,j⟩
      rw [gate_eval,← h0]
      simp only [tail,Sum.elim_inl,Sum.elim_inr]
      rw [← coefficients_of_degree f.2.1.val p hp]
      exact hr i j
    · rintro ⟨r,hr⟩
      obtain ⟨p,hp,h0,he⟩ := gate_polynomial _ a (fun z => r (.inl z))
      refine ⟨p,hp,h0,fun i => (represents (f.2.2 i) _ _).mpr ⟨fun c => r (.inr ⟨i,c⟩),?_⟩⟩
      intro j
      rw [hr ⟨i,j⟩,gate_eval,he]

end Foundations.ThresholdFormulaMatrix
