import Definitions.Def_Foundations_RandomPrefixFull
import Definitions.Def_Foundations_DualFinalMask

/-! # Randomized prefix reduction for the two CMAC final-block classes
The source embedding supplies a distinct class and final-block representation
for each admissible message. The two masks are independent. -/
namespace Foundations.DualMaskPrefixGame
open SigabaNeo Cslib EncodedPRF RandomPrefixHybrid MaskedLastPrefix

noncomputable def words {X M : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype M]
    (embed : M ↪ DualFinalMask.Msg X) : Finset (List X) :=
  Finset.univ.image fun z : (Bool → X) × M => DualFinalMask.enc z.1 (embed z.2)

def encode {X M : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype M]
    (embed : M ↪ DualFinalMask.Msg X) (k : Bool → X) (m : M) : words embed :=
  ⟨DualFinalMask.enc k (embed m), Finset.mem_image.mpr ⟨(k,m),Finset.mem_univ _,rfl⟩⟩

theorem security {X M Y : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype M] [DecidableEq M]
    [Fintype Y] [Nonempty Y] (embed : M ↪ DualFinalMask.Msg X) (Q : ℕ) (a : Tree M Y)
    (limit : ∀ f, (transcript f a).2.length ≤ Q) (F : PMF (words embed → Y)) :
    let K := Probability.PMF.uniformOfFintype (Bool → X)
    let U := Probability.PMF.uniformOfFintype (words embed → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    let r := fun (u v : words embed) => related u.val v.val
    let w := fun b G => RandomPrefixHybrid.guarded r (encode embed) K G a b
    |prob (source (encode embed) K F) (fun z => (transcript z.2 a).1=true) -
      prob V (fun f => (transcript f a).1=true)| ≤
      max |w false F - w false U| |w true F - w true U| + (Q.choose 2 : ℝ)/Fintype.card X := by
  dsimp only
  rw [←mul_one_div]
  apply RandomPrefixFull.security (Probability.PMF.uniformOfFintype (Bool → X)) (encode embed)
    (fun (u v : words embed) => related u.val v.val) (fun u => Or.inl ⟨[],by simp⟩) (fun _ _ h => h.symm)
    (1/(Fintype.card X:ℝ)) (by positivity) _ Q a limit F
  intro x y ne
  exact DualFinalMask.bound (embed x) (embed y) (fun h => ne (embed.injective h))

end Foundations.DualMaskPrefixGame
