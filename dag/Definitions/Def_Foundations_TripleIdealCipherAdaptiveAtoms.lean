import Definitions.Def_Foundations_TripleIdealCipherObserved
import Definitions.Def_Foundations_TripleIdealCipherLayers

/-! With the standard permutation and the other key tables frozen, the
probability of each reachable adaptive transcript is a permutation completion
count. The last public permutation is expressed in standard-oracle coordinates. -/
namespace Foundations.TripleIdealCipher.AdaptiveAtoms
open PermutationDomains Alignment PartialMatch Observed
variable {K X : Type} [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
abbrev Label := Fin 3

def finish (S : Equiv.Perm X) (i : Label) := if i=2 then S else Equiv.refl X

noncomputable def tables (ks : Label ↪ K) (S : Equiv.Perm X) (other : Tables K X)
    (p : Labels Label X) : Tables (Option K) X
  | none => S
  | some j => if ks (Function.invFun ks j)=j then
      (p (Function.invFun ks j)).trans (finish S (Function.invFun ks j)) else other j

private theorem selected (ks : Label ↪ K) (S : Equiv.Perm X) (other : Tables K X)
    (p : Labels Label X) (i : Label) :
    tables ks S other p (some (ks i)) = (p i).trans (finish S i) := by
  simp [tables,Function.leftInverse_invFun ks.injective i]

def records (ks : Label ↪ K) (S : Equiv.Perm X) (t : List (Entry (Option K) X)) : Edges X :=
  fun i => ((t.toFinset.filter (fun e => e.1=some (ks i))).image
    (fun e => (e.2.1,(finish S i).symm e.2.2)))

theorem mem (ks : Label ↪ K) (S : Equiv.Perm X) (t : List (Entry (Option K) X))
    (i : Label) (x y : X) :
    (x,y) ∈ records ks S t i ↔ (some (ks i),x,finish S i y) ∈ t := by
  constructor
  · intro h
    obtain ⟨⟨u,z,w⟩,he,eq⟩ := Finset.mem_image.mp h
    obtain ⟨ht,rfl⟩ := Finset.mem_filter.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa using ht
  · intro h
    exact Finset.mem_image.mpr ⟨(some (ks i),x,finish S i y),
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h,rfl⟩,by simp⟩

theorem transcript (ks : Label ↪ K) (S : Equiv.Perm X) (other : Tables K X)
    (ask : Ask (Option K) X) (q : ℕ) (base p : Labels Label X) :
    let t := log ask (tables ks S other base) q
    log ask (tables ks S other p) q = t ↔ fits (records ks S t) p := by
  dsimp only
  rw [replay]
  let t := log ask (tables ks S other base) q
  have valid := (replay ask (tables ks S other base) (tables ks S other base) q).mp rfl
  constructor
  · rintro agree i ⟨x,y⟩ h
    have ha := agree _ _ _ ((mem ks S t i x y).mp h)
    rw [selected] at ha
    exact (finish S i).injective ha
  · intro fit u x y he
    have ha := valid _ _ _ he
    cases u with
    | none => exact ha
    | some j =>
      by_cases hj : ks (Function.invFun ks j)=j
      · let i := Function.invFun ks j
        have hi : ks i=j := hj
        have hx : (x,(finish S i).symm y) ∈ records ks S t i := by
          apply (mem ..).mpr
          simpa [hi] using he
        rw [← hi,selected]
        simpa using congrArg (finish S i) (fit i _ hx)
      · simpa [tables,hj] using ha

theorem compare_atom (ks : Label ↪ K) (S : Equiv.Perm X) (other : Tables K X)
    (ask : Ask (Option K) X) (q : ℕ) (base : Labels Label X) :
    let t := log ask (tables ks S other base) q
    let R := records ks S t
    let h := ∑ i, (R i).card
    let atom (p : Labels Label X) := log ask (tables ks S other p) q = t
    let den := (Nat.card (Labels Label X):ℝ)
    ¬threePath R → (1-2*(h:ℝ)^2/Fintype.card X)*
      ((Nat.card {p // atom p}:ℝ)/den) ≤
      (Nat.card {p : Labels Label X // atom (fun i => edge p i (rotate i))}:ℝ)/den := by
  dsimp only
  intro good
  have fb := (transcript ks S other ask q base base).mp rfl
  have ok : Consistent (records ks S (log ask (tables ks S other base) q)) := by
    intro i e f
    have he := fb i e.val e.property
    have hf := fb i f.val f.property
    constructor
    · intro hx
      exact Subtype.ext (Prod.ext hx (he.symm.trans ((congrArg (base i) hx).trans hf)))
    · intro hy
      exact Subtype.ext (Prod.ext ((base i).injective (he.trans (hy.trans hf.symm))) hy)
  have count (f : Labels Label X → Labels Label X) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun p : Labels Label X => transcript ks S other ask q base (f p)))
  have ci := count id
  dsimp only [id] at ci
  rw [ci,count (fun p i => edge p i (rotate i))]
  exact Observed.bound _ ok good

end Foundations.TripleIdealCipher.AdaptiveAtoms
