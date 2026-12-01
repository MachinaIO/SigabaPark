import Definitions.Def_Foundations_TripleIdealCipherPartialMatch

/-! Observed normalized input/output pairs for each of the three secret keys.
The component comparison is charged only for vertices incident to recorded
edges. Empty layers, repeated observations, and forward/inverse observations
of the same edge require no special cases. -/
namespace Foundations.TripleIdealCipher.Observed
open Alignment PartialMatch
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
abbrev Edges (X : Type) := Fin 3 → Finset (X × X)

def prevLayer (i : Fin 3) := i-1

private theorem undo (i : Fin 3) : prevLayer (rotate i) = i := by
  change i+1-1=i
  simp

def visible (R : Edges X) (i : Fin 3) :=
  (R i).image Prod.fst ∪ (R (prevLayer i)).image Prod.snd

def Consistent (R : Edges X) : Prop :=
  ∀ i (e f : ↥(R i)), (e.val.1=f.val.1 → e=f) ∧ (e.val.2=f.val.2 → e=f)

def src {R : Edges X} (ok : Consistent R) (i : Fin 3) : ↥(R i) ↪ ↥(visible R i) :=
  ⟨fun e => ⟨e.val.1,Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.property)⟩,
   fun e f h => (ok i e f).1 (congrArg Subtype.val h)⟩

def dst {R : Edges X} (ok : Consistent R) (i : Fin 3) : ↥(R i) ↪ ↥(visible R (rotate i)) :=
  ⟨fun e => ⟨e.val.2,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa only [undo] using e.property))⟩,
   fun e f h => (ok i e f).2 (congrArg Subtype.val h)⟩

def threePath (R : Edges X) := ∃ i x y z w,
    (x,y) ∈ R i ∧ (y,z) ∈ R (rotate i) ∧ (z,w) ∈ R (rotate (rotate i))

private theorem forest {R : Edges X} (ok : Consistent R) (h : ¬threePath R) :
    Paths.NoThree (source (src ok)) (target (dst ok)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ ⟨k,g⟩ he hf
  let vertex := fun z : (v : Fin 3) × ↥(visible R v) => (z.1,z.2.val)
  have h₁ : (rotate i,e.val.2) = (j,f.val.1) := congrArg vertex he
  have h₂ : (rotate j,f.val.2) = (k,g.val.1) := congrArg vertex hf
  obtain ⟨rfl,xy⟩ := Prod.mk.inj h₁
  obtain ⟨rfl,yz⟩ := Prod.mk.inj h₂
  apply h
  exact ⟨i,e.val.1,e.val.2,f.val.2,g.val.2,e.property,xy ▸ f.property,yz ▸ g.property⟩

def fits (R : Edges X) (p : Labels (Fin 3) X) := ∀ i e, e ∈ R i → p i e.1=e.2

theorem bound (R : Edges X) (ok : Consistent R) (noPath : ¬threePath R) :
    let h := ∑ i, (R i).card
    let den := (Nat.card (Labels (Fin 3) X):ℝ)
    let ind := (Nat.card {p : Labels (Fin 3) X // fits R p}:ℝ)/den
    let cor := (Nat.card {p : Labels (Fin 3) X // fits R (fun i => edge p i (rotate i))}:ℝ)/den
    (1-2*(h:ℝ)^2/Fintype.card X)*ind ≤ cor := by
  classical
  let sites : Restrictions (fun i => ↥(visible R i)) X := fun _ => Function.Embedding.subtype _
  have cmp := compare sites (src ok) (dst ok) (forest ok noPath)
  have orig (p : Labels (Fin 3) X) : matchEdges sites (src ok) (dst ok) p ↔ fits R p := by
    exact ⟨fun hm i e he => hm i ⟨e,he⟩,fun hm i e => hm i _ e.property⟩
  have eqc (f : Labels (Fin 3) X → Labels (Fin 3) X) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun p : Labels (Fin 3) X => orig (f p)))
  dsimp only at cmp ⊢
  have ei := eqc id
  dsimp only [id] at ei
  rw [ei, eqc (fun p i => edge p i (rotate i))] at cmp
  let m := ∑ i, (visible R i).card
  let h := ∑ i, (R i).card
  have per (i : Fin 3) : (visible R i).card ≤ (R i).card+(R (prevLayer i)).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have rot : (∑ i, (R (prevLayer i)).card) = h :=
    (Equiv.subRight (1:Fin 3)).sum_comp (fun i => (R i).card)
  have hm : m ≤ 2*h := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
    rw [Finset.sum_add_distrib,rot] at hsum
    change m ≤ h+h at hsum
    omega
  simp only [Fintype.card_coe] at cmp
  rw [← mul_div_assoc]
  apply le_trans _ cmp
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sub_le_sub_left
  have hn : (0:ℝ)< Fintype.card X := by positivity
  apply (div_le_div_iff₀ (by positivity) hn).mpr
  have hh : m*(m-1) ≤ (2*h)^2 := by
    rw [pow_two];gcongr <;> omega
  have hh' : ((m*(m-1):ℕ):ℝ) ≤ (2*(h:ℝ))^2 := by exact_mod_cast hh
  change ((m*(m-1):ℕ):ℝ)*(Fintype.card X:ℝ) ≤ (2*(h:ℝ)^2)*(2*Fintype.card X)
  nlinarith [mul_le_mul_of_nonneg_right hh' hn.le]

end Foundations.TripleIdealCipher.Observed
