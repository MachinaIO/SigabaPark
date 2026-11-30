import Definitions.Def_Foundations_RandomPrefixHybrid
import Definitions.Def_Foundations_HashIndexedXor

/-! # PMAC0's position-dependent input masks (Theorem 6.11)
Distinct indexed blocks collide for at most one mask in the prime field.
The adaptive switch applies to an entire program, including repeated inputs. -/
namespace Foundations.ParallelMaskPrime
open Cslib SigabaNeo EncodedPRF HashComposeTrace

def offset {p L : ℕ} (index : Fin L ↪ ZMod p) (k : ZMod p) (x : Fin L × ZMod p) :=
  x.2 + index x.1 * k

theorem pair {p L : ℕ} [Fact p.Prime] (index : Fin L ↪ ZMod p)
    (x y : Fin L × ZMod p) (hne : x≠y) :
    prob (Probability.PMF.uniformOfFintype (ZMod p)) (fun k => offset index k x = offset index k y)
      ≤ 1/(p:ℝ) := by
  classical
  let U := Probability.PMF.uniformOfFintype (ZMod p)
  let k₀ := (y.2-x.2)/(index x.1-index y.1)
  have unique (k : ZMod p) (h : offset index k x = offset index k y) : k=k₀ := by
    by_cases pos : x.1=y.1
    · have hxy : x.2=y.2 := add_right_cancel (by simpa only [offset,pos] using h)
      exact (hne (Prod.ext pos hxy)).elim
    · apply (eq_div_iff (sub_ne_zero.mpr (fun he => pos (index.injective he)))).mpr
      unfold offset at h
      linear_combination h
  unfold prob
  apply le_trans (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top U {k₀})
    (U.toOuterMeasure.mono (show {k | offset index k x = offset index k y} ⊆ {k₀} from unique)))
  rw [PMF.toOuterMeasure_apply_singleton];simp [U,Probability.PMF.uniformOfFintype_apply,one_div]

theorem switch_bound {p L : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [Nonempty Y]
    (index : Fin L ↪ ZMod p) (a : Tree (Fin L × ZMod p) Y)
    (Q : ℕ) (depth : ∀ f, (record f a).2.length ≤ Q*L) :
    let K := Probability.PMF.uniformOfFintype (ZMod p)
    let U := Probability.PMF.uniformOfFintype (ZMod p → Y)
    let V := Probability.PMF.uniformOfFintype ((Fin L × ZMod p) → Y)
    |prob (K.bind fun k => U.map fun f => (transcript (f ∘ offset index k) a).1) (·=true) -
      prob (V.map fun f => (transcript f a).1) (·=true)| ≤ ((Q*L).choose 2 : ℝ)/p := by
  dsimp only
  apply HashComposeHybrid.ideal_switch _ _ _ _ (by positivity)
  intro f
  have h := HashComposeSecurity.collision _ (offset index) _ (pair index) ((record f a).2.map Prod.fst).toFinset
  apply h.trans
  rw [mul_one_div]
  gcongr
  exact (List.toFinset_card_le _).trans (by simpa using depth f)

end Foundations.ParallelMaskPrime
