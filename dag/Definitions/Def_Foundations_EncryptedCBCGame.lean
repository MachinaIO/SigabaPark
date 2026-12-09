import Definitions.Def_Foundations_CBCFreshCollision
import Definitions.Def_Foundations_HashComposeHybrid

/-! # The ECBC oracle-program reduction (Theorem 6.6)
ECBC applies an independent outer keyed function to the zero-IV CBC tag.
The inner PRF estimate is used only on a fixed batch of at most Q inputs. -/
namespace Foundations.EncryptedCBCGame
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision HashComposeTrace

theorem sets {n L Q : ℕ} (F : PMF (Block n → Block n)) (space : L*Q < 2^n) (δ : ℝ)
    (prf : ∀ a : Tree (Block n) (Block n), (∀ g, (transcript g a).2.length ≤ (L+1)*Q) →
      |prob (experiment (PMF.pure a) F) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block n → Block n))) (·=true)| ≤ δ)
    (S : Finset (Input n L)) (size : S.card ≤ Q) :
    prob F (fun g => ¬Set.InjOn (tag g) (S : Set (Input n L))) ≤
      δ + (Q:ℝ)^2*((L+1:ℕ):ℝ)^2/2^n + (Q.choose 2 : ℝ)/2^n := by
  classical
  let t := Fintype.card S
  have ht : t ≤ Q := by simpa [t] using size
  let m : Fin t ↪ Input n L := (Fintype.equivFin S).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ S))
  have h := CBCFreshCollision.bound m ((Nat.mul_le_mul_left L ht).trans_lt space) F
  have hp := prf (expand (probe m)) (fun g => (h.1 g).trans (Nat.mul_le_mul_left _ ht))
  change |baseWin m F - baseWin m _| ≤ δ at hp
  have eq (g : Block n → Block n) : Set.InjOn (tag g) (S : Set (Input n L)) ↔ Function.Injective (tag g ∘ m) := by
    constructor
    · intro hi i j hij
      apply m.injective
      exact hi ((Fintype.equivFin S).symm i).property ((Fintype.equivFin S).symm j).property hij
    · intro hi x hx y hy eq
      let i := (Fintype.equivFin S) ⟨x,hx⟩
      let j := (Fintype.equivFin S) ⟨y,hy⟩
      have xi : m i = x := by simp [m,i]
      have yj : m j = y := by simp [m,j]
      have ij : i=j := hi (a₁:=i) (a₂:=j) (by simpa only [Function.comp_apply,xi,yj] using eq)
      exact xi.symm.trans ((congrArg m ij).trans yj)
  simp only [eq]
  apply h.2.trans
  gcongr

theorem security {n L Q : ℕ} (F G : PMF (Block n → Block n)) (space : L*Q < 2^n)
    (δ : ℝ) (hn : 0 ≤ δ)
    (prf : ∀ a : Tree (Block n) (Block n), (∀ g, (transcript g a).2.length ≤ (L+1)*Q) →
      |prob (experiment (PMF.pure a) F) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block n → Block n))) (·=true)| ≤ δ)
    (a : Tree (Input n L) (Block n)) (depth : ∀ f, (record f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Input n L → Block n)
    let w := fun (D : PMF (Block n → Block n)) => prob (F.bind fun g => D.map fun f =>
      (transcript f (forward (tag g) a)).1) (·=true)
    (∀ g f, (transcript f (forward (tag g) a)).2.length ≤ Q) ∧
    |w G - prob (V.map fun f => (transcript f a).1) (·=true)| ≤ |w G - w U| +
      (δ + (Q:ℝ)^2*((L+1:ℕ):ℝ)^2/2^n + (Q.choose 2 : ℝ)/2^n) := by
  dsimp only
  constructor
  · intro g f; rw [forward_trace,List.length_map,←erases]; simpa using depth (f ∘ tag g)
  · apply (abs_sub_le _ _ _).trans
    apply add_le_add (le_refl _)
    simp only [forward_trace]
    apply HashComposeHybrid.ideal_switch F tag a _ (by positivity)
    intro f
    apply sets F space δ prf
    exact (List.toFinset_card_le _).trans (by simpa using depth f)

end Foundations.EncryptedCBCGame
