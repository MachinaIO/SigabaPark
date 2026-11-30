import Definitions.Def_Foundations_HashComposeMachineView

/-! # Native machine bound for the random-function hybrid of hash-then-PRF
The outsider receives binary replies through a codec and may make arbitrary
malformed requests. The hidden hash key is independent of its private coins. -/
namespace Foundations.HashComposeMachineSwitch
open SigabaNeo Cslib HashComposeMachineView EncodedPRF HashComposeTrace

noncomputable def composeLaw {K M X Y : Type} (μ : PMF K) (h : K → M → X) (F : PMF (X → Y)) :
    PMF (M → Y) := μ.bind fun k => F.map fun g => g ∘ h k

noncomputable def win {M Y : Type} (c : Codec M Y) (A : Machine 1) (x : W) (F : PMF (M → Y)) :=
  prob (F.bind (output c A x)) (·=true)

theorem switch_on_sets {K M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (h : K → M → X) (c : Codec M Y)
    (A : Machine 1) (x : W) (δ : ℝ) (hn : 0 ≤ δ)
    (fail : ∀ S : Finset M, S.card ≤ A.time → prob μ (fun k => ¬Set.InjOn (h k) (S : Set M)) ≤ δ) :
    let U := Probability.PMF.uniformOfFintype (X → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    |win c A x (composeLaw μ h U) - win c A x V| ≤ δ := by
  dsimp only
  let U := Probability.PMF.uniformOfFintype (X → Y)
  let V := Probability.PMF.uniformOfFintype (M → Y)
  have cv (F : PMF (M → Y)) : F.bind (output c A x) = _ := view c A x F id
  unfold win
  rw [CarterWegman.prob_true,CarterWegman.prob_true,cv,cv]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
  intro ω
  let a := ProbOracleComp.fixCoins (program c A x) ω
  have hstat := HashComposeHybrid.ideal_switch μ h a δ hn (by
    intro f
    apply fail
    exact (List.toFinset_card_le _).trans (by simpa [a] using clock c A x ω f))
  dsimp only at hstat
  rw [CarterWegman.prob_true,CarterWegman.prob_true] at hstat
  simpa only [composeLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,id_eq] using hstat

theorem switch_bound {K M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (h : K → M → X) (c : Codec M Y)
    (A : Machine 1) (x : W) (ε : ℝ) (hn : 0 ≤ ε)
    (pair : ∀ a b, a≠b → prob μ (fun k => h k a = h k b) ≤ ε) :
    let U := Probability.PMF.uniformOfFintype (X → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    |win c A x (composeLaw μ h U) - win c A x V| ≤ (A.time.choose 2 : ℝ)*ε := by
  apply switch_on_sets _ _ _ _ _ _ (by positivity)
  intro S hS
  apply (HashComposeSecurity.collision μ h ε pair S).trans
  gcongr

end Foundations.HashComposeMachineSwitch
