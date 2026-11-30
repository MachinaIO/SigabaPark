import Definitions.Def_Foundations_CBCFixedView
import CslibFrontier.Probability.Product

/-! # Adaptive reprogramming of a hidden uniform point (the CMAC seed query) -/
namespace Foundations.CMACSeedPoint
open SigabaNeo Cslib EncodedPRF HashComposeTrace
open PrefixCBCExpansion (Block)

theorem count {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (a b : X → Bool) (S : Finset X) (agree : ∀ x ∉ S,a x=b x) :
    let U := Probability.PMF.uniformOfFintype X
    |prob (U.map a) (·=true) - prob (U.map b) (·=true)| ≤ (S.card:ℝ)/Fintype.card X := by
  classical
  let A := Finset.univ.filter (fun x => a x=true)
  let B := Finset.univ.filter (fun x => b x=true)
  have sub (c d : X → Bool) (eq : ∀ x ∉ S,c x=d x) :
      (Finset.univ.filter (fun x => c x=true)).card ≤ (Finset.univ.filter (fun x => d x=true)).card+S.card := by
    apply le_trans (b := ((Finset.univ.filter (fun x => d x=true)) ∪ S).card) _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro x hx
    by_cases hs : x ∈ S
    · exact Finset.mem_union_right _ hs
    · exact Finset.mem_union_left _ (by simpa [eq x hs] using hx)
  have card (c : X → Bool) : prob ((Probability.PMF.uniformOfFintype X).map c) (·=true)=
      ((Finset.univ.filter (fun x => c x=true)).card:ℝ)/Fintype.card X := by
    unfold prob
    rw [PMF.toOuterMeasure_map_apply,Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    congr 2
    apply congrArg Finset.card
    ext z
    simp
  dsimp only
  rw [card,card,←sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card X)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_sub_le_iff.mpr
  have h : (A.card:ℝ) ≤ B.card + S.card := by exact_mod_cast sub a b agree
  have j : (B.card:ℝ) ≤ A.card + S.card := by exact_mod_cast sub b a (fun x hx => (agree x hx).symm)
  change (A.card:ℝ)-B.card ≤ S.card ∧ (B.card:ℝ)-A.card ≤ S.card
  constructor <;> linarith

def patched {n : ℕ} (d : Block n → Block n) (s : Block n) (f : Block n → Block n) :=
  Function.update f (d s) s

theorem point {n : ℕ} (d : Block n ≃ Block n) (a : Tree (Block n) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let S := Probability.PMF.uniformOfFintype (Block n)
    |prob (U.bind fun f => S.map fun s => (transcript (patched d s f) a).1) (·=true) -
      prob (U.map fun f => (transcript f a).1) (·=true)| ≤ (Q:ℝ)/2^n := by
  classical
  dsimp only
  rw [CarterWegman.prob_true,CarterWegman.prob_true,←PMF.bind_pure_comp]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
  intro f
  let T := ((record f a).2.map Prod.fst).toFinset
  let bad := T.map d.symm.toEmbedding
  let S := Probability.PMF.uniformOfFintype (Block n)
  have eq (s : Block n) (hs : s ∉ bad) :
      (transcript (patched d s f) a).1=(transcript f a).1 := by
    have miss : d s ∉ T := fun h => hs (Finset.mem_map.mpr ⟨d s,h,by simp⟩)
    have r := (record_eq f (patched d s f) a).2 (by
      intro z hz
      have ne : z ≠ d s := fun e => miss (by simpa [T,←e] using hz)
      simp [patched,ne])
    simpa only [←erases,r]
  have h := count (fun s => (transcript (patched d s f) a).1) (fun _ => (transcript f a).1) bad eq
  have size : bad.card ≤ Q := by
    have lim := limit f
    rw [←erases] at lim
    simpa [bad,T] using (List.toFinset_card_le ((record f a).2.map Prod.fst)).trans (by simpa using lim)
  dsimp only at h
  rw [CarterWegman.prob_true,CarterWegman.prob_true] at h
  have hc : S.map (fun _ => (transcript f a).1)=PMF.pure (transcript f a).1 := PMF.map_const ..
  change |_ - ((S.map (fun _ => (transcript f a).1)) true).toReal| ≤ _ at h
  rw [hc] at h
  exact h.trans (by rw [BitString.card,Nat.cast_pow,Nat.cast_ofNat];gcongr)

end Foundations.CMACSeedPoint
