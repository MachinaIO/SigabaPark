import Definitions.Def_Foundations_TripleIdealCipherPaths
import Definitions.Def_Foundations_TripleIdealCipherCoefficient

/-! Comparison of an arbitrary observed partial matching under independent
and composition-constrained permutations. The error is relative, so the
bound can be summed over mutually exclusive adaptive transcripts. -/
namespace Foundations.TripleIdealCipher.PartialMatch
open Alignment
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

def rotate : Fin 3 ↪ Fin 3 := (Equiv.addRight (1 : Fin 3)).toEmbedding

def source {D E : Fin 3 → Type} (s : ∀ i, E i ↪ D i) : Sigma E ↪ Sigma D :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _) s

def target {D E : Fin 3 → Type} (t : ∀ i, E i ↪ D (rotate i)) : Sigma E ↪ Sigma D :=
  Function.Embedding.sigmaMap rotate t

def matchEdges {D E : Fin 3 → Type} (sites : Restrictions D X) (s : ∀ i, E i ↪ D i)
    (t : ∀ i, E i ↪ D (rotate i)) (p : Labels (Fin 3) X) :=
  ∀ i e, p i (sites i (s i e)) = sites (rotate i) (t i e)

theorem compare {D E : Fin 3 → Type} [∀ i,Fintype (D i)] [∀ i,Fintype (E i)]
    (sites : Restrictions D X) (s : ∀ i, E i ↪ D i) (t : ∀ i, E i ↪ D (rotate i))
    (free : Paths.NoThree (source s) (target t)) :
    let m := ∑ i, Fintype.card (D i)
    let all := Nat.card (Labels (Fin 3) X)
    let independent := Nat.card {p : Labels (Fin 3) X // matchEdges sites s t p}
    let correlated := Nat.card {p : Labels (Fin 3) X // matchEdges sites s t (fun i => edge p i (rotate i))}
    (1 - (m*(m-1):ℕ)/(2*(Fintype.card X:ℝ)))*(independent:ℝ)/all ≤ (correlated:ℝ)/all := by
  classical
  let C := {v // Paths.Root (target t) v}
  let comps : Restrictions D C := fun i => {
    toFun := fun v => Paths.rootOf (source s) (target t) free ⟨i,v⟩
    inj' := by
      intro v w eq
      have he := Paths.separate (source s) (target t) free Sigma.fst
        (fun e => by rfl) (v := ⟨i,v⟩) (w := ⟨i,w⟩) rfl eq
      simpa using he }
  have covers (c : C) : ∃ i v, comps i v = c :=
    ⟨c.val.1,c.val.2,Paths.cover (source s) (target t) free c⟩
  let origins : Restrictions E X := fun i => (s i).trans (sites i)
  let dest : Restrictions E X := fun i => (t i).trans (sites (rotate i))
  have forest : (∑ i, Fintype.card (D i)) = Fintype.card C + ∑ i, Fintype.card (E i) := by
    simpa [C,Nat.card_eq_fintype_card,Fintype.card_sigma] using Paths.size (target t)
  have lb := Coefficient.relative sites comps origins covers forest
  let A := Nat.card (Labels (Fin 3) X)
  let B := Nat.card {p : Labels (Fin 3) X // matchEdges sites s t p}
  let F := Nat.card (Restrictions E X)
  let G := {p : Labels (Fin 3) X // ∀ i j (v : D i) (w : D j), comps i v = comps j w →
      edge p i j (sites i v) = sites j w}
  let H := {p : Labels (Fin 3) X // matchEdges sites s t (fun i => edge p i (rotate i))}
  have embed : Nat.card G ≤ Nat.card H := by
    let g (p : G) : H := ⟨p.val, fun i e => p.property _ _ _ _
      (Paths.same (source s) (target t) free ⟨i,e⟩)⟩
    exact Nat.card_le_card_of_injective g (fun _ _ he => Subtype.ext (congrArg (fun z : H => z.val) he))
  have cardEq : B*F = A := by
    have equiv : {p : Labels (Fin 3) X // matchEdges sites s t p} ≃
        {p : Labels (Fin 3) X // read origins p = dest} := Equiv.subtypeEquivRight fun p => by
      constructor
      · intro h; funext i; ext e; exact h i e
      · intro h i e; exact congrArg (fun a : Restrictions E X => a i e) h
    exact (congrArg (·*F) (Nat.card_congr equiv)).trans (fibers origins dest)
  haveI : Nonempty (Restrictions E X) := ⟨origins⟩
  have hF : 0 < F := Nat.card_pos
  have hA : 0 < A := Nat.card_pos
  have eq : (B:ℝ)*F = A := by exact_mod_cast cardEq
  let m := ∑ i, Fintype.card (D i)
  let loss := 1 - (m*(m-1):ℕ)/(2*(Fintype.card X:ℝ))
  change loss / F ≤ (Nat.card G:ℝ)/A at lb
  change loss*B/A ≤ (Nat.card H:ℝ)/A
  calc
    _ = loss/F := by apply (div_eq_div_iff (by positivity) (by positivity)).mpr; rw [mul_assoc,eq]
    _ ≤ _ := lb.trans (div_le_div_of_nonneg_right (by exact_mod_cast embed) (by positivity))

end Foundations.TripleIdealCipher.PartialMatch
