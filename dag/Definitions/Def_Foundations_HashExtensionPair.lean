import CslibFrontier.Probability.PMF.UniformPoint
import Definitions.Def_Foundations_HashExtensionBlock
import Definitions.Def_Foundations_HashExtensionCost
import Definitions.Def_Foundations_HashAuthGame

/-! # Prefix-free PRF to pair collision resistance (Boneh–Shoup 7.3)
The fixed pair probe makes two distinct, compatible requests. Its ideal success
is exactly 2^-outLen. Extendability transfers every original collision to those
two requests, including when one of the original messages is a prefix of the other. -/
namespace Foundations.HashExtensionPair
open scoped ENNReal
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock
open EncodedPRFPrefixGame (Table decode_tuple)
open HashExtensionProbe (machine)

def admissible (p : Params) (s : Msg) := IsInput p s ∧ s.length < p.maxBlocks
def ext (p : Params) (s t : Msg) := s ++ [chooseBlock p.blockLen s t]
def extR (p : Params) (s t : Msg) := t ++ [chooseBlock p.blockLen s t]

theorem extended (p : Params) (hn : 0<p.blockLen) (s t : Msg) (hs : admissible p s)
    (ht : admissible p t) (hne : s≠t) :
    let a := ext p s t
    let b := extR p s t
    a ≠ [] ∧ b ≠ [] ∧ IsInput p a ∧ IsInput p b ∧ a ≠ b ∧
      ¬ProperPrefix a b ∧ ¬ProperPrefix b a := by
  have valid (w : Msg) (hw : admissible p w) : IsInput p (w++[chooseBlock p.blockLen s t]) := by
    refine ⟨by simpa using hw.2,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hw.1.2 x hx
    · simp at hx; subst x; exact length_choose .. 
  refine ⟨by simp [ext],by simp [extR],valid _ hs,valid _ ht,?_,compatible _ hn s t⟩
  exact fun eq => hne (List.append_cancel_right eq)

noncomputable def probe (p : Params) (s t : Msg) :=
  machine (encodeTuple (ext p s t)) (encodeTuple (extR p s t)) p.outLen

theorem obs {σ : Type} (D : PMF (W × σ)) :
    outputsOne D = prob (D.map (fun r => decide (r.1=[true]))) (·=true) := by
  unfold outputsOne prob
  rw [PMF.toOuterMeasure_map_apply]
  congr 2
  ext r; simp

theorem observations (p : Params) (s t : Msg) (g : Msg → PMF W)
    (hn : 0<p.blockLen) (hs : admissible p s) (ht : admissible p t) (hne : s≠t)
    (wf : ∀ w, IsInput p w → ∀ y ∈ (g w).support, y.length=p.outLen) :
    ((probe p s t).runWith (pfOracle p g) (paramsWord p) []).map (fun r => decide (r.1=[true])) =
      (g (ext p s t)).bind fun u => (g (extR p s t)).map fun v => decide (u=v) := by
  classical
  let a := ext p s t
  let b := extR p s t
  obtain ⟨ha,hb,hva,hvb,hab,pab,pba⟩ := extended p hn s t hs ht hne
  have one : pfOracle p g (0,encodeTuple a) [] = (g a).map (fun y => (y,[(a,y)])) := by
    unfold pfOracle
    rw [decode_tuple]
    simp [a,ha,hva]
  have two (u : W) : pfOracle p g (0,encodeTuple b) [(a,u)] =
      (g b).map (fun y => (y,[(a,u),(b,y)])) := by
    unfold pfOracle
    rw [decode_tuple]
    simp [a,b,hb,hvb,hab,pab,pba]
  rw [probe,HashExtensionProbe.driver_law,one,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro u hu
  simp only [Function.comp_apply]
  rw [two u,PMF.map_comp,PMF.map_comp]
  rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  simp [Function.comp_def,List.take_of_length_le (wf a hva u hu).le,
    List.take_of_length_le (wf b hvb v hv).le]

noncomputable def pairLaw (p : Params) (I : Impl PRF.sig) (s t : Msg) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (eval p I k s).bind fun u => (eval p I k t).map fun v => decide (u=v)

theorem real (p : Params) (I : Impl PRF.sig) (wf : WellFormed p I) (s t : Msg)
    (hn : 0<p.blockLen) (hs : admissible p s) (ht : admissible p t) (hne : s≠t) :
    outputsOne (pfExp p (realFun p I) (probe p s t)) =
      prob (pairLaw p I (ext p s t) (extR p s t)) (·=true) := by
  rw [obs,pfExp,realFun,PMF.bind_map,PMF.map_bind]
  apply congrArg (fun μ => prob μ (·=true))
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  exact observations p s t _ hn hs ht hne (fun w hw y hy =>
    wf k w (BitString.length_of_mem_support_uniformList hk) hw y hy)

theorem ideal (p : Params) (s t : Msg) (hn : 0<p.blockLen) (hs : admissible p s)
    (ht : admissible p t) (hne : s≠t) :
    outputsOne (pfExp p (idealFun p) (probe p s t)) = 1/(2:ℝ)^p.outLen := by
  rw [obs,pfExp,idealFun,PMF.pure_bind,observations _ _ _ _ hn hs ht hne
    (fun _ _ _ hy => BitString.length_of_mem_support_uniformList hy),CarterWegman.prob_true]
  let U := uniformWord p.outLen
  have mass (u : W) (hu : u ∈ U.support) :
      (U.map (fun v => decide (u=v))) true = ((2:ℝ≥0∞)^p.outLen)⁻¹ := by
    rw [← PMF.bind_pure_comp]
    exact (Probability.PMF.bind_pure_decide_eq_apply_true U u).trans
      (CarterWegman.uniformWord_apply (BitString.length_of_mem_support_uniformList hu))
  have e : (U.bind (fun u => U.map (fun v => decide (u=v)))) true = ((2:ℝ≥0∞)^p.outLen)⁻¹ := by
    rw [PMF.bind_apply]
    calc _ = ∑' u, U u * (((2:ℝ≥0∞)^p.outLen)⁻¹) := by
           apply tsum_congr
           intro u
           by_cases h : u ∈ U.support
           · rw [mass u h]
           · simp [(PMF.apply_eq_zero_iff U u).mpr h]
         _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
  rw [e]
  simp [one_div]

end Foundations.HashExtensionPair
