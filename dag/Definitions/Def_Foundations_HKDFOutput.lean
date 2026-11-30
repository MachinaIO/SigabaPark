import Definitions.Def_Foundations_HKDFChain

/-! # Extract-then-expand with prefix truncation and explicit distinguishers -/
namespace Foundations.HKDFChain
open Cslib Cslib.Probability
abbrev Block (d : ℕ) := Fin d → Octet
def flatten (q d : ℕ) : (Fin q → Block d) ≃ (Fin (q*d) → Octet) :=
  (Equiv.curry _ _ Octet).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))
def bytes {L q d : ℕ} (fit : L ≤ q*d) (F : Fin q → Row (Block d)) : Fin L → Octet :=
  flatten q d (chain q F none) ∘ Fin.castLE fit

theorem bytes_uniform {L q d : ℕ} (fit : L ≤ q*d) :
    (PMF.uniformOfFintype (Fin q → Row (Block d))).map (bytes fit) =
      PMF.uniformOfFintype (Fin L → Octet) := by
  let e : Fin L ↪ Fin (q*d) := ⟨Fin.castLE fit,fun _ _ h => Fin.ext (congrArg (Fin.val (n := q*d)) h)⟩
  calc _ = (((PMF.uniformOfFintype (Fin q → Row (Block d))).map (fun F => chain q F none)).map
          (flatten q d)).map (fun f => f ∘ e) := by rw [PMF.map_comp,PMF.map_comp]; rfl
       _ = _ := by rw [chain_uniform,PMF.uniformOfFintype_map_equiv]
                   exact PMF.uniformOfFintype_pi_map_comp_embedding e

def macRows {q d : ℕ} (hq : q ≤ 255) (info : List Octet)
    (mac : Block d → List Octet → Block d) (k : Block d) :
    Fin q → Row (Block d) := fun i z => mac k (wire hq info i z)

noncomputable def test {X : Type} (μ : PMF X) (D : X → Bool) := ((μ.map D) true).toReal

theorem security {L q d : ℕ} (fit : L ≤ q*d) (hq : q ≤ 255)
    (info secretSalt : List Octet) (mac : Block d → List Octet → Block d)
    (extract : List Octet → List Octet → Block d) (source : PMF (List Octet))
    (D : (Fin L → Octet) → Bool) :
    let keys := source.map (extract secretSalt)
    let unif := PMF.uniformOfFintype (Block d)
    let rows := macRows hq info mac
    let expandTest := D ∘ bytes fit
    let keyTest := expandTest ∘ rows
    |test keys keyTest - test (PMF.uniformOfFintype (Fin L → Octet)) D| ≤
      |test keys keyTest - test unif keyTest| +
      |test (unif.map rows) expandTest - test (PMF.uniformOfFintype (Fin q → Row (Block d))) expandTest| := by
  intro keys unif rows expandTest keyTest
  have hk : test (unif.map rows) expandTest = test unif keyTest := by simp [test,keyTest,PMF.map_comp]
  have hi : test (PMF.uniformOfFintype (Fin q → Row (Block d))) expandTest =
      test (PMF.uniformOfFintype (Fin L → Octet)) D := by
    unfold test expandTest
    rw [← PMF.map_comp,bytes_uniform]
  rw [hk,hi]; apply abs_sub_le

end Foundations.HKDFChain
