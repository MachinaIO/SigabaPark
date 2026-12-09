import Definitions.Def_Foundations_GaloisMaskGame
import Definitions.Def_Foundations_SealedTagFreshMachine
import Definitions.Def_Foundations_SealedTagHybrid

/-! Theorem 9.3, second one-time MAC adversary in (9.12). A uniformly random
fresh pad opens any fixed payload to independent message and tag words of the
decoded lengths. The equality includes the actual one-use forgery experiment. -/
namespace Foundations.SealedTagFreshSecurity
open SigabaNeo Cslib SealedTagFreshMachine

noncomputable def splitCandidate (m : ℕ) (u : W) := encodeTuple [u.take m,u.drop m]
theorem splitLaw (m t : ℕ) :
    (uniformWord (m+t)).map (splitCandidate m) = distribution m t := by
  rw [distribution,uniformWord,BitString.uniformList_add,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  have hl := BitString.length_of_mem_support_uniformList hx
  rw [PMF.map_comp]
  apply congrArg (fun f => (uniformWord t).map f)
  funext y
  simp [Function.comp_def,splitCandidate,← hl]

noncomputable def fresh (p : MAC.Params) (I : Impl MAC.sig) (k : W) (m n : ℕ) (u : W) :=
  (uniformWord n).bind fun pad => MAC.forgeryWins p I k [] (splitCandidate m (OTP.xorWord u pad))

theorem law (p : MAC.Params) (I : Impl MAC.sig) (m t n : ℕ) (u : W) (hl : u.length=m+t) (hn : m+t≤n) :
    ((uniformWord p.keyLen).bind fun k => fresh p I k m n u) =
      EtM.OneTime.forge p I (forger p m t) := by
  rw [experiment]
  apply congrArg (PMF.bind _)
  funext k
  rw [← splitLaw,PMF.bind_map,← hl]
  have he := StreamCipher.uniformWord_bind_xorWord n u (hl ▸ hn)
  rw [← he,PMF.bind_bind]
  simp [fresh,PMF.pure_bind]

theorem maximum (p : MAC.Params) (I : Impl MAC.sig) (t n : ℕ)
    (quota : ∀ A : Machine 1, WinBits p.secBits A.cost (prob (EtM.OneTime.forge p I A) (·=true)))
    (choices : PMF (ℕ × W))
    (fits : ∀ z ∈ choices.support, z.1≤n ∧ z.2.length=z.1+t ∧ z.1+t≤n) :
    WinBits p.secBits (budget p n t)
      (prob (choices.bind (fun z => (uniformWord p.keyLen).bind fun k => fresh p I k z.1 n z.2)) (·=true)) := by
  let D := fun z : ℕ × W => (uniformWord p.keyLen).bind fun k => fresh p I k z.1 n z.2
  let c : ℝ := (budget p n t : ℝ)/2^p.secBits
  have hc : 0≤c := by dsimp [c]; positivity
  have h (z : ℕ × W) (hz : z ∈ choices.support) : prob (D z) (·=true) ≤ c := by
    obtain ⟨hm,hl,hp⟩ := fits z hz
    dsimp [D]
    rw [law p I z.1 t n z.2 hl hp]
    have he := quota (forger p z.1 t)
    unfold WinBits at he
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2^p.secBits)).mpr
    rw [mul_comm]
    apply he.trans
    exact_mod_cast (cost p z.1 t).trans (by unfold budget; gcongr)
  have hb : prob (choices.bind D) (·=true) ≤ c := by
    unfold prob
    rw [← ENNReal.toReal_ofReal hc]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    apply CramerShoup.outer_bind_le_const
    intro z hz
    apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hc).mpr
    exact h z hz
  unfold WinBits
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2^p.secBits)).mp hb

end Foundations.SealedTagFreshSecurity
