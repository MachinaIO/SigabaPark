import Definitions.Def_Foundations_CBCBranchPaths
import Definitions.Def_Foundations_CMACFixedPrefix

/-! Query one CBC seed and use its value to encode the rest of an adaptive multiblock session. -/
namespace Foundations.CMACSeededCBC
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion
variable {n L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
def test (z : CBCInput n L) (e : Block n → X ↪ CBCInput n L) (a : Tree X (Block n)) :
    Tree (CBCInput n L) (Block n) := .liftBind z fun s => forward (e s) a

theorem trace (z : CBCInput n L) (e : Block n → X ↪ CBCInput n L) (a : Tree X (Block n))
    (g : CBCInput n L → Block n) :
    transcript g (test z e a)=
      ((transcript (g ∘ e (g z)) a).1,z::(transcript (g ∘ e (g z)) a).2.map (e (g z))) := by
  change ((transcript g (forward _ a)).1,z::(transcript g (forward _ a)).2)=_
  rw [forward_trace]

theorem ideal (z : CBCInput n L) (e : Block n → X ↪ CBCInput n L)
    (disjoint : ∀ s x,e s x≠z) :
    let U := Probability.PMF.uniformOfFintype (CBCInput n L → Block n)
    U.map (fun g => g ∘ e (g z))=Probability.PMF.uniformOfFintype (X → Block n) := by
  classical
  let U := Probability.PMF.uniformOfFintype (CBCInput n L → Block n)
  let S := Probability.PMF.uniformOfFintype (Block n)
  have upd := Probability.PMF.uniformOfFintype_update (γ:=Block n) z
  have h := congrArg (PMF.map (fun (g : CBCInput n L → Block n) => g ∘ e (g z))) upd
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,Function.update_self,Function.update_of_ne (disjoint _ _)] at h
  change U.map _=_
  refine h.symm.trans ?_
  have eq (s : Block n) : U.map (fun f x => f (e s x))=Probability.PMF.uniformOfFintype (X → Block n) :=
    Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α:=Block n) (e s)
  change (S.bind fun s => U.map (fun f x => f (e s x)))=_
  simp_rw [eq]
  rw [PMF.bind_const]

theorem smooth (z : CBCInput n L) (e : Block n → X ↪ CBCInput n L) (disjoint : ∀ s x,e s x≠z)
    (a : Tree X (Block n)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q)
    (pf : ∀ g : CBCInput n L → Block n,CBCPrefixFree (z::(transcript (g ∘ e (g z)) a).2.map (e (g z)))) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (X → Block n)
    let tags := U.map (fun f => cbcMacFinite f ∘ e (cbcMacFinite f z))
    |prob (tags.map (fun f => (transcript f a).1)) (·=true)-
      prob (R.map (fun f => (transcript f a).1)) (·=true)| ≤ ((Q+1:ℕ):ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  let t := test z e a
  have adm : CBCAdmissible (Q+1) t := by
    intro g
    change CBCPrefixFree (transcript g (test z e a)).2 ∧ (transcript g (test z e a)).2.length≤Q+1
    rw [trace]
    exact ⟨pf g,by simpa using limit (g ∘ e (g z))⟩
  have h := CBCSharpAdaptive.adaptive n (Q+1) L (PMF.pure t) (by
    intro u hu;have := (PMF.mem_support_iff ..).2 hu;rw [PMF.mem_support_pure_iff] at this;exact this ▸ adm)
  simp only [cbcRealSuccess,cbcIdealSuccess,Bind.bind,Pure.pure,PMF.pure_bind] at h
  let V := Probability.PMF.uniformOfFintype (CBCInput n L → Block n)
  change |(((Probability.PMF.uniformOfFintype (Block n → Block n)).map (fun f => (transcript (cbcMacFinite f) t).1)) true).toReal-
    ((V.map (fun f => (transcript f t).1)) true).toReal|≤_ at h
  simp only [t,trace] at h
  dsimp only
  rw [←ideal z e disjoint]
  simpa only [CarterWegman.prob_true,PMF.map_comp,Function.comp_def,V] using h
end Foundations.CMACSeededCBC
