import Definitions.Def_Foundations_CBCEncodedInputs

/-! # Adaptive CBC smoothing for branch-dependent prefix-free query histories (Theorem 6.3) -/
namespace Foundations.CBCBranchPaths
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCFixedView (trees codec)

def Paths {m n L : ℕ} (e : Block m ↪ CBCInput n L) (A : Machine 1) (x : W) : Prop :=
  ∀ t ∈ (trees m n A x).support, ∀ f : Block m → Block n,
    CBCPrefixFree ((transcript f t).2.map e)

theorem smooth {m n L : ℕ} (e : Block m ↪ CBCInput n L)
    (A : Machine 1) (x : W) (pf : Paths e A x) :
    let D := trees (m) n A x
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Block (m) → Block n)
    |prob (experiment D (U.map (fun g => cbcMacFinite g ∘ e))) (·=true) -
      prob (experiment D V) (·=true)| ≤ (A.time:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  let D := trees (m) n A x
  have adm (a : Tree (CBCInput n (L)) (Block n)) (ha : (D.map (forward e)) a ≠ 0) : CBCAdmissible A.time a := by
    have mem := (PMF.mem_support_iff _ _).2 ha
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
    have safe := pf t ht
    obtain ⟨ω,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    intro g
    change CBCPrefixFree (transcript g (forward e _)).2 ∧ (transcript g (forward e _)).2.length ≤ A.time
    rw [forward_trace]
    refine ⟨safe (g ∘ e),?_⟩
    simp only [List.length_map]
    rw [←HashComposeTrace.erases];simpa using clock (codec m n) A x ω (g ∘ e)
  have b := CBCSharpAdaptive.adaptive n A.time (L) _ adm
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  have real : cbcRealSuccess n (L) (D.map (forward e)) =
      prob (experiment D (U.map (fun g => cbcMacFinite g ∘ e))) (·=true) := by
    change _ = prob (experiment D _) _
    have transport := forward_real e (U.map cbcMacFinite) D
    simp only [PMF.map_comp,Function.comp_def] at transport
    calc _ = prob (experiment (D.map (forward e)) (U.map cbcMacFinite)) (·=true) := by
           rw [experiment,PMF.bind_map,CarterWegman.prob_true];rfl
         _ = _ := congrArg (fun d : PMF Bool => prob d (·=true)) transport
  have ideal : cbcIdealSuccess n (L) (D.map (forward e)) =
      prob (experiment D (Probability.PMF.uniformOfFintype (Block (m) → Block n))) (·=true) := by
    rw [←forward_ideal e D,experiment,CarterWegman.prob_true]
    rfl
  rw [real,ideal] at b
  exact b
end Foundations.CBCBranchPaths
