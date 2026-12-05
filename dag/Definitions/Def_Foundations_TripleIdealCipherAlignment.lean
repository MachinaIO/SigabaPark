import Definitions.Def_Foundations_TripleIdealCipherFrozen

/-! Correlated three-permutation transcript counting. Label the vertices of
each layer by a private uniform permutation. An edge reads from one layer
and decodes in the next. All vertices of an observed path must therefore
receive the same private label. Distinct path components may be assigned
distinct labels, giving a lower bound on the actual correlated event. -/
namespace Foundations.TripleIdealCipher.Alignment
open PermutationDomains
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
abbrev Labels (I X : Type) := I → Equiv.Perm X
abbrev Restrictions {I : Type} (D : I → Type) (X : Type) := (i : I) → D i ↪ X

def read {D : I → Type} (sites : Restrictions D X) (s : Labels I X) : Restrictions D X :=
  fun i => (sites i).trans (s i).toEmbedding

/-- All restrictions of the independent layer permutations have equal-size fibers. -/
theorem fibers {D : I → Type} [∀ i,Fintype (D i)] (sites a : Restrictions D X) :
    Nat.card {s : Labels I X // read sites s = a} * Nat.card (Restrictions D X) =
      Nat.card (Labels I X) := by
  classical
  let F (b : Restrictions D X) := {s : Labels I X // read sites s = b}
  have equal (b : Restrictions D X) : Nat.card (F a) = Nat.card (F b) := by
    choose σ hs using fun i => Equiv.Perm.exists_extending_pair (a i) (b i) (a i).injective (b i).injective
    let E : Labels I X ≃ Labels I X := Equiv.piCongrRight (fun i => Equiv.equivCongr (Equiv.refl X) (σ i))
    apply Nat.card_congr (E.subtypeEquiv ?_)
    intro s
    constructor
    · intro h
      funext i
      ext v
      change σ i (read sites s i v) = b i v
      rw [h,hs]
    · intro h
      funext i
      ext v
      apply (σ i).injective
      rw [hs]
      exact congrArg (fun t : Restrictions D X => t i v) h
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv (read sites))
  rw [Fintype.card_sigma] at hh
  simp only [← Nat.card_eq_fintype_card] at hh
  change (∑ b, Nat.card (F b)) = _ at hh
  simpa only [← equal,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card,Nat.mul_comm] using hh

/-- A string of correlated permutations is represented by decoding the private
label of the source point in the target layer. The factors around a cycle cancel. -/
def edge (s : Labels I X) (i j : I) : Equiv.Perm X := (s i).trans (s j).symm

theorem cycle (s : Labels I X) (i j k : I) :
    ((edge s i j).trans (edge s j k)).trans (edge s k i) = Equiv.refl X := by
  ext x
  simp [edge]

/-- For each layer the component labels must be distinct within that layer.
The family covers the component set, so different assignments to components
give disjoint sets of consistent permutation tables. -/
theorem lower {D : I → Type} [∀ i,Fintype (D i)] {C : Type} [Fintype C]
    (sites : Restrictions D X) (part : Restrictions D C)
    (covered : ∀ c, ∃ i v, part i v = c) :
    let good := {s : Labels I X // ∀ i j (v : D i) (w : D j), part i v = part j w →
      edge s i j (sites i v) = sites j w}
    Nat.card (C ↪ X) * Nat.card (Labels I X) ≤ Nat.card good * Nat.card (Restrictions D X) := by
  classical
  let A := Labels I X
  let good := {s : A // ∀ i j (v : D i) (w : D j), part i v = part j w →
    edge s i j (sites i v) = sites j w}
  let f := fun (g : C ↪ X) (i : I) => (part i).trans g
  let F := fun g : C ↪ X => {s : A // read sites s = f g}
  let inc (z : (g : C ↪ X) × F g) : good := ⟨z.2.val,by
    intro i j v w eq
    apply (z.2.val j).injective
    simp only [edge,Equiv.trans_apply,Equiv.apply_symm_apply]
    change read sites z.2.val i v = read sites z.2.val j w
    rw [z.2.property]
    exact congrArg z.1 eq⟩
  have inj : Function.Injective inc := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have hs : x.val = y.val := congrArg Subtype.val he
    have hab : a=b := by
      ext c
      obtain ⟨i,v,rfl⟩ := covered c
      change f a i v = f b i v
      rw [← x.property, ← y.property, hs]
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext hs)
  have h := Nat.card_le_card_of_injective inc inj
  have hf (g : C ↪ X) := fibers sites (f g)
  change Nat.card (C ↪ X) * Nat.card A ≤ Nat.card good * Nat.card (Restrictions D X)
  calc
    _ = ∑ _ : C ↪ X, Nat.card A := by simp [Nat.card_eq_fintype_card]
    _ = ∑ g : C ↪ X, Nat.card (F g) * Nat.card (Restrictions D X) :=
      Finset.sum_congr rfl fun g _ => (hf g).symm
    _ = Nat.card ((g : C ↪ X) × F g) * Nat.card (Restrictions D X) := by
      rw [← Finset.sum_mul];simp [Nat.card_eq_fintype_card,Fintype.card_sigma]
    _ ≤ _ := Nat.mul_le_mul_right _ h

end Foundations.TripleIdealCipher.Alignment
