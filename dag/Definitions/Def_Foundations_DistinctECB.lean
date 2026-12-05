import Definitions.Def_Foundations_DeterministicCounterSwitch
import Mathlib.Logic.Equiv.Fintype

/-! # ECB on a fixed pair of distinct-block messages
Boneh–Shoup Theorem 4.1, pp. 104–106. A permutation relabels the first
ordered plaintext into the second. Uniform random permutations therefore
give identical ciphertext distributions, without a birthday term. -/
namespace Foundations.DistinctECB
open SigabaNeo Cslib PRFOutputBlocks DeterministicCounter.Switch

def bytes {n t : ℕ} (e : Fin t ↪ BitString n) (π : Equiv.Perm (BitString n)) :=
  (List.ofFn fun i => PRF.funWord (π (e i))).flatten

theorem ideal_same (n t : ℕ) (e₀ e₁ : Fin t ↪ BitString n) :
    (Probability.PMF.uniformOfFintype (Equiv.Perm (BitString n))).map (bytes e₀) =
      (Probability.PMF.uniformOfFintype (Equiv.Perm (BitString n))).map (bytes e₁) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair e₀ e₁ e₀.injective e₁.injective
  conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulRight σ),PMF.map_comp]
  congr 1
  funext π
  simp [Function.comp_def,bytes,Equiv.Perm.mul_apply,hσ]

noncomputable def ciphertext (p : BlockCipher.Params) (t : ℕ) (e : Fin t ↪ BitString p.blockLen)
    (law : PMF (Word → PMF Word)) :=
  law.bind fun g => collect (PRPSwitch.prfParams 0 p.keyLen p.blockLen) g (points e)

theorem ideal_bytes (p : BlockCipher.Params) (t : ℕ) (e : Fin t ↪ BitString p.blockLen) :
    ciphertext p t e (BlockCipher.idealPerm p) =
      (Probability.PMF.uniformOfFintype (Equiv.Perm (BitString p.blockLen))).map (bytes e) := by
  rw [ciphertext,BlockCipher.idealPerm,PMF.bind_map,← PMF.bind_pure_comp]
  congr 1
  funext π
  change collect _ (PRF.applyFun (⇑π)) _ = PMF.pure _
  rw [word_law 0 p.keyLen p.blockLen t e]
  simp [bytes,List.map_ofFn,Function.comp_def]

noncomputable def frame (p : BlockCipher.Params) (t : ℕ) := PRG.challengeWord
  (params 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) t)

noncomputable def wrapper (p : BlockCipher.Params) (t : ℕ) (e : Fin t ↪ BitString p.blockLen) (A : Machine) :=
  Reduction.red 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) t e A

theorem wrapper_law (p : BlockCipher.Params) (t : ℕ) (e : Fin t ↪ BitString p.blockLen)
    (A : Machine) (law : PMF (Word → PMF Word)) (hg : ∀ g ∈ law.support, PRPSwitch.ShortFun p.blockLen g) :
    outputsOne (BlockCipher.bcExp p law (wrapper p t e A)) =
      A.acceptProb ((ciphertext p t e law).map (frame p t)) := by
  have hh := game_view 0 0 p.keyLen p.blockLen t e A law hg (BlockCipher.paramsWord p)
  apply hh.trans
  unfold view oracleView ciphertext Machine.acceptProb frame
  simp only [queries_run (PRPSwitch.prfParams 0 p.keyLen p.blockLen),PMF.bind_map,PMF.bind_bind,Function.comp_def]
  rfl

theorem fixed_pair (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (hc : BlockCipher.Correct p E)
    (t : ℕ) (es : Bool → Fin t ↪ BitString p.blockLen) (A : Machine) :
    let real := fun b => A.acceptProb ((ciphertext p t (es b) (BlockCipher.realPerm p E)).map (frame p t))
    ∃ b : Bool, let B := wrapper p t (es b) A
      |real false-real true| ≤ 2*|outputsOne (BlockCipher.bcExp p (BlockCipher.realPerm p E) B) -
        outputsOne (BlockCipher.bcExp p (BlockCipher.idealPerm p) B)| ∧
      B.cost ≤ Reduction.factor 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) t (es b)*A.cost := by
  let real := fun b => A.acceptProb ((ciphertext p t (es b) (BlockCipher.realPerm p E)).map (frame p t))
  let ideal := fun b => A.acceptProb ((ciphertext p t (es b) (BlockCipher.idealPerm p)).map (frame p t))
  have hi : ideal false = ideal true := by simp only [ideal,ideal_bytes];rw [ideal_same _ _ (es false) (es true)]
  have H := abs_sub_le (real false) (ideal false) (real true)
  by_cases hb : |real false-ideal false| ≤ |real true-ideal true|
  · refine ⟨true,?_,Reduction.red_cost ..⟩
    rw [wrapper_law _ _ _ _ _ (PRPSwitch.shortFun_real _ _ hc),wrapper_law p t _ A (BlockCipher.idealPerm p) (PRPSwitch.shortFun_perm _)]
    change |real false-real true| ≤ 2*|real true-ideal true|
    rw [abs_sub_comm (ideal false),hi] at H
    rw [hi] at hb
    linarith
  · refine ⟨false,?_,Reduction.red_cost ..⟩
    rw [wrapper_law _ _ _ _ _ (PRPSwitch.shortFun_real _ _ hc),wrapper_law p t _ A (BlockCipher.idealPerm p) (PRPSwitch.shortFun_perm _)]
    change |real false-real true| ≤ 2*|real false-ideal false|
    rw [abs_sub_comm (ideal false)] at H
    rw [← hi] at hb
    linarith

end Foundations.DistinctECB
