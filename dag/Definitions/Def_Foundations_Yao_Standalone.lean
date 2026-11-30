import Definitions.Def_Foundations_Yao_PrepCost
import Definitions.Def_Foundations_Yao_SecurityC

/-! # Standalone security of the compiled Yao garbling machines
Boneh–Shoup §23.3. The garbling algorithms and obliviousness reductions have
uniform polynomial costs. The remaining premise is a polynomial family of
authenticity reductions. All cost constants precede the circuit and PRF parameters.
-/
namespace Foundations.Yao.Standalone
open SigabaNeo Garbling

def size (p : Params) (k κ ι : ℕ) := p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1

def factor (p : Params) (k κ ι : ℕ) (g : Impl PRF.sig) (C e : ℕ) :=
  C*(size p k κ ι)^e*(PRF.cost g)^e

theorem of_authReduction :
    ∃ K d Co eo : ℕ, 1 ≤ eo ∧ ∀ (Ca ea : ℕ), 1 ≤ ea →
    ∀ (p : Params) (k κ ι : ℕ) (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
    PRFComputes (prfParams k κ ι) g F → PRF.WellFormed (prfParams k κ ι) g →
    p.gates < 2^ι → PRF.Secure (prfParams k κ ι) g →
    (∀ (A : Machine 1) (j : Fin (nW p)), ∃ B : Machine 1,
      AuthReductionLaw p ι κ F k A B j ∧ B.cost ≤ factor p k κ ι g Ca ea*A.cost^ea) →
    (2:ℝ)^(p.secBits*eo)*(4*(nW p:ℝ)^2*factor p k κ ι g Co eo) ≤ 2^k →
    (2:ℝ)^(p.secBits*(ea+1))*(4*(nW p:ℝ)^2*factor p k κ ι g Ca ea) ≤ 2^k →
    (2:ℝ)^p.secBits*(((nW p:ℝ)+2)*p.outputs) ≤ 2^κ →
    let I := GarbleCost.impl p k κ ι g
    Garbling.cost I ≤ factor p k κ ι g K d ∧ LawsC p ι κ F I ∧ Correct p I ∧
      Oblivious p I ∧ Authentic p I ∧ OutputSimulatable p I := by
  obtain ⟨K,d,hcost⟩ := GarbleCost.uniform
  obtain ⟨Co,eo,ho,hred⟩ := PrepCost.uniform
  refine ⟨K,d,Co,eo,ho,?_⟩
  intro Ca ea ha p k κ ι g F hc hw hs hsec hA hpo hpa hst
  have h := GarbleCost.laws (p:=p) hc hw
  have hF := fLen_of hc hw
  exact ⟨hcost p k κ ι g,h,h.correct hF,h.oblivious_of_reduction_poly hc hw hs.le hsec _ eo ho
    (hred p k κ ι g F hc) hpo,h.authentic_of_reduction hc hw hs hsec _ ea ha hA hpa hst,h.outputSimulatable hF⟩
end Foundations.Yao.Standalone
