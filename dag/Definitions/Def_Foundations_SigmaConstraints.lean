import Definitions.Def_Foundations_Game
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # ElGamal statement transformations for interactive proofs

Boneh–Shoup v0.6, Examples 20.1–20.6, §20.2.1 and §20.4.1. We express
group equations in exponent coordinates in the prime field. All public coordinates
stand for group elements in the wire protocol; the identities below are statements
about relations and do not require an algorithm computing discrete logarithms.
-/
namespace Foundations.SigmaConstraints
variable {F : Type} [Field F]

def Enc (u v e r x : F) : Prop := v=r ∧ e=u*r+x

theorem equal_plaintexts (u v e u' v' e' r r' : F) :
    (∃ m, Enc u v e r m ∧ Enc u' v' e' r' m) ↔
      v=r ∧ v'=r' ∧ e-e'=u*r-u'*r' := by
  constructor
  · rintro ⟨m,⟨a,b⟩,a',b'⟩
    exact ⟨a,a',by rw [b,b'];ring⟩
  · rintro ⟨a,a',h⟩
    exact ⟨e-u*r,⟨a,by ring⟩,a',by linear_combination -h⟩

theorem rerandomization (u v e v' e' : F) :
    (∃ r r' m, Enc u v e r m ∧ Enc u v' e' r' m) ↔
      ∃ s, v-v'=s ∧ e-e'=u*s := by
  constructor
  · rintro ⟨r,r',m,⟨a,b⟩,a',b'⟩
    exact ⟨r-r',by rw [a,a'],by rw [b,b'];ring⟩
  · rintro ⟨s,h,h'⟩
    refine ⟨v,v',e-u*v,⟨rfl,by ring⟩,rfl,?_⟩
    linear_combination -h' + u*h

theorem encrypted_bits_or (u v e : F) :
    (∃ r b, Enc u v e r b ∧ (b=0 ∨ b=1)) ↔
      (∃ r, v=r ∧ e=u*r) ∨ (∃ r, v=r ∧ e-1=u*r) := by
  constructor
  · rintro ⟨r,b,⟨hv,he⟩,hb⟩
    rcases hb with rfl | rfl
    · exact Or.inl ⟨r,hv,by simpa using he⟩
    · exact Or.inr ⟨r,hv,by linear_combination he⟩
  · rintro (⟨r,hv,he⟩|⟨r,hv,he⟩)
    · exact ⟨r,0,⟨hv,by simpa using he⟩,Or.inl rfl⟩
    · exact ⟨r,1,⟨hv,by linear_combination he⟩,Or.inr rfl⟩

/-- The two replacement equations for one multiplication gate, with its auxiliary
encryption of the left input. The temporary opening is uniquely determined. -/
theorem multiplication (u v e r x y z : F) (h : Enc u v e r x) :
    z=x*y ↔ ∃ t, v*y=t ∧ e*y=u*t+z := by
  obtain ⟨rfl,rfl⟩ := h
  constructor
  · rintro rfl
    exact ⟨v*y,rfl,by ring⟩
  · rintro ⟨_,rfl,h⟩
    linear_combination -h

theorem encrypted_bit_square (u v e r b : F) (h : Enc u v e r b) :
    (b=0 ∨ b=1) ↔ ∃ t, v*b=t ∧ e*b=u*t+b := by
  rw [← multiplication _ _ _ _ _ _ _ h]
  constructor
  · rintro (rfl|rfl) <;> simp
  · intro eq
    have hz : b*(b-1)=0 := by linear_combination -eq
    exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp

/-- Linearise all gates in one assignment without changing the other constraints. -/
theorem circuit {I : Type} (u v e r x y z : I → F) (rest : Prop)
    (openings : ∀ i, Enc (u i) (v i) (e i) (r i) (x i)) :
    (rest ∧ ∀ i, z i=x i*y i) ↔
      ∃ temp : I → F, rest ∧ ∀ i, v i*y i=temp i ∧ e i*y i=u i*temp i+z i := by
  constructor
  · rintro ⟨hr,hg⟩
    refine ⟨fun i => v i*y i,hr,fun i => ⟨rfl,?_⟩⟩
    obtain ⟨t,ht,he⟩ := (multiplication _ _ _ _ _ _ _ (openings i)).mp (hg i)
    simpa only [← ht] using he
  · rintro ⟨temp,hr,hg⟩
    exact ⟨hr,fun i => (multiplication _ _ _ _ _ _ _ (openings i)).mpr ⟨temp i,hg i⟩⟩

theorem polynomial_powers (a : F) (xs : ℕ → F) (d : ℕ)
    (start : xs 0=1) (step : ∀ i<d, xs (i+1)=a*xs i) :
    ∀ i≤d, xs i=a^i := by
  intro i hi
  induction i with
  | zero => simpa using start
  | succ i ih => rw [step i (by omega),ih (by omega),pow_succ];ring

theorem polynomial_evaluation (a b : F) (xs coeff : ℕ → F) (d : ℕ)
    (start : xs 0=1) (step : ∀ i<d, xs (i+1)=a*xs i) :
    b=∑ i ∈ Finset.range (d+1), coeff i * xs i ↔
    b=∑ i ∈ Finset.range (d+1), coeff i * a^i := by
  have eq : (∑ i ∈ Finset.range (d+1), coeff i * xs i) = ∑ i ∈ Finset.range (d+1), coeff i * a^i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [polynomial_powers a xs d start step i (Finset.mem_range.mp hi |> Nat.le_of_lt_succ)]
  rw [eq]

/-- Shared randomizer and separate public keys for the encrypted binary digits. -/
theorem range_constraints {d : ℕ} (r : F) (u e b : Fin d → F) (x : F)
    (openings : ∀ i, e i=u i*r+b i) :
    ((∀ i,b i=0 ∨ b i=1) ∧ x=∑ i, (2:F)^i.val*b i) ↔
    ∃ t : Fin d → F, (∀ i,r*b i=t i ∧ e i*b i=u i*t i+b i) ∧
      x=∑ i, (2:F)^i.val*b i := by
  constructor
  · rintro ⟨hb,hx⟩
    refine ⟨fun i => r*b i,fun i => ?_,hx⟩
    obtain ⟨_,ht,he⟩ := (encrypted_bit_square (u i) r (e i) r (b i) ⟨rfl,openings i⟩).mp (hb i)
    exact ⟨rfl,by simpa only [← ht] using he⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨fun i => (encrypted_bit_square (u i) r (e i) r (b i) ⟨rfl,openings i⟩).mpr ⟨_,ht i⟩,hx⟩
end Foundations.SigmaConstraints
