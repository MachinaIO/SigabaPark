import Definitions.Def_Foundations_BlockMACPackage

/-! # Concrete strong-forgery bound for the packaged fixed-length block MAC -/
namespace Foundations.BlockMACForgery
open SigabaNeo Cslib PRFMAC PRFMAC.TapeRed
abbrev W := List Bool

noncomputable def family (κ : ℕ) (tag : W → W → W) : PMF (W → PMF W) :=
  (uniformWord κ).map (fun k m => PMF.pure (tag k m))

theorem bound (bits κ n w : ℕ) (b : W) (M : Machine) (hd : M.Deterministic)
    (tag : W → W → W) (law : ∀ k m : W,k.length=κ → m.length=n →
      M.run (encodeTuple [b,k,m])=PMF.pure (encodeTuple [tag k m]) ∧ (tag k m).length=w)
    (A : Machine 1) :
    let p := params bits κ n
    let f := prfParams bits κ n w
    let I := BlockMACPackage.impl p b M hd
    let B := machB bits κ n w A
    MAC.Correct p I ∧ B.cost ≤ redFactor bits κ n w * A.cost ∧
      prob (MAC.forgeExp p I A) (·=true) ≤
        |outputsOne (PRF.prfExp f (family κ tag) B) - outputsOne (PRF.prfExp f (PRF.idealFun f) B)| + (1/2)^w := by
  let p := params bits κ n
  let f := prfParams bits κ n w
  let I := BlockMACPackage.impl p b M hd
  let B := machB bits κ n w A
  have laws (k m : W) (hk : k.length=κ) (hm : MAC.IsMsg p m) :
      MAC.sign p I k m=PMF.pure (tag k m) ∧
      ∀ t,MAC.accepts p I k m t=PMF.pure (decide (tag k m=t)) := by
    obtain ⟨hs,hv⟩ := BlockMACPackage.laws p b M hd k m hk hm
    rw [(law k m hk (isMsg_params.mp hm)).1] at hs hv
    simpa [I,PRFMAC.dec1_encodeTuple_single] using And.intro hs hv
  have corr : MAC.Correct p I := by
    intro k m hk hm
    obtain ⟨hs,hv⟩ := laws k m hk hm
    unfold MAC.honestLaw
    rw [hs,PMF.pure_bind,hv]
    simp
  refine ⟨corr,cost_machB_le ..,?_⟩
  have eq : MAC.forgeExp p I A = (family κ tag).bind fun g => gameWith p g A := by
    rw [forgeExp_eq_forgeWith,family,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    have len : k.length=κ := BitString.length_of_mem_support_uniformList hk
    apply forgeWith_congr
    · intro x hx;exact (laws k x len hx).1
    · intro x t hx;simpa [accLaw] using (laws k x len hx).2 t
  have red := reductionLaw_trelay bits bits κ n w A
  have real := outputsOne_prfExp p f A B red (family κ tag) (by
    intro g hg
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    intro x hx
    exact ⟨tag k x,(law _ _ (BitString.length_of_mem_support_uniformList hk) hx).2,rfl⟩)
  have ideal := outputsOne_prfExp p f A B red (PRF.idealFun f) (detFun_ideal f)
  have hi := prob_ideal_le p f (fun _ => isMsg_params) A
  change prob (MAC.forgeExp p I A) _ ≤ |outputsOne (PRF.prfExp f (family κ tag) B) - outputsOne (PRF.prfExp f (PRF.idealFun f) B)| + _
  rw [eq,←real]
  have hh := le_abs_self (outputsOne (PRF.prfExp f (family κ tag) B) - outputsOne (PRF.prfExp f (PRF.idealFun f) B))
  change _ ≤ (1/2:ℝ)^w at hi
  linarith

end Foundations.BlockMACForgery
