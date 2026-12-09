import Definitions.Def_Foundations_ECBCTwoRates

/-! # Separating the two independent primitive advantages of truncated ECBC
Each random tape of the original distinguisher costs at most Q outer calls.
The CBC set-collision test costs at most (L+1)Q inner calls. -/
namespace Foundations.ECBCMixedDomain
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView HashComposeMachineSwitch

noncomputable def table {M : Type} {n w L : ℕ} (hw : w≤n) (e : M ↪ Input n L)
    (F G : PMF (Block n → Block n)) :=
  F.bind fun f => G.map fun g => TruncatedCBC.first hw ∘ g ∘ tag f ∘ e
theorem bound {M : Type} [Fintype M] [DecidableEq M] {n w L : ℕ} (hw : w≤n) (e : M ↪ Input n L) (F G : PMF (Block n → Block n))
    (c : Codec M (Block w)) (A : Machine 1) (x : W) (space : L*A.time<2^n) (δ η : ℝ) (hd : 0≤δ) (he : 0≤η)
    (hF : ECBCTwoRates.advantage ((L+1)*A.time) F δ) (hG : ECBCTwoRates.advantage A.time G η) :
    let R := Probability.PMF.uniformOfFintype (M → Block w)
    |win c A x (table hw e F G)-win c A x R|≤
      η+(δ+(A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n)+(A.time.choose 2:ℝ)/2^n) := by
  classical
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let h := fun f : Block n → Block n => tag f ∘ e
  let R := Probability.PMF.uniformOfFintype (M → Block w)
  let V := Probability.PMF.uniformOfFintype (Block n → Block w)
  have eq : table hw e F U=composeLaw F h V := by
    have norm := TruncatedCBC.uniform hw (Function.Embedding.refl (Block n))
    change U.map (fun g => TruncatedCBC.first hw ∘ g)=V at norm
    simp only [table,composeLaw,←norm,PMF.map_comp];rfl
  have switch : |win c A x (table hw e F U)-win c A x R|≤δ+(A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n)+(A.time.choose 2:ℝ)/2^n := by
    rw [eq]
    apply switch_on_sets _ _ _ _ _ (δ+(A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n)+(A.time.choose 2:ℝ)/2^n) (by positivity)
    intro S hS
    have z := ECBCSharp.sets F space δ hF (S.image e) (Finset.card_image_le.trans hS)
    unfold prob at z ⊢
    apply le_trans _ z
    apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) (F.toOuterMeasure.mono ?_)
    intro f bad good
    apply bad
    intro a ha b hb eq
    exact e.injective (good (Finset.mem_image_of_mem e ha) (Finset.mem_image_of_mem e hb) eq)
  refine (abs_sub_le _ (win c A x (table hw e F U)) _).trans (add_le_add ?_ switch)
  have cv (D : PMF (M → Block w)) : D.bind (output c A x)=_ := view c A x D id
  unfold win
  rw [CarterWegman.prob_true,CarterWegman.prob_true,cv,cv]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ he
  intro ω
  let a := ProbOracleComp.fixCoins (program c A x) ω
  simp only [table,PMF.map_bind,PMF.map_comp,Function.comp_def,id_eq]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ he
  intro f
  let t := forward (h f) (TruncatedCBC.truncate hw a)
  have cap (g : Block n → Block n) : (transcript g t).2.length≤A.time := by
    simp only [t,forward_trace,TruncatedCBC.trace,List.length_map]
    rw [←HashComposeTrace.erases]
    simpa [a] using clock c A x ω (TruncatedCBC.first hw ∘ g ∘ h f)
  have gap := hG t cap
  unfold experiment at gap
  simp only [PMF.pure_map,←PMF.bind_pure_comp] at gap
  rw [CarterWegman.prob_true,CarterWegman.prob_true] at gap
  simpa only [t,h,forward_trace,TruncatedCBC.trace,Function.comp_def,PMF.pure_bind,←PMF.bind_pure_comp,a,U] using gap
end Foundations.ECBCMixedDomain
