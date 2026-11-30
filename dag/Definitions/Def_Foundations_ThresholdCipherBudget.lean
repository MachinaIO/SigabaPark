import Definitions.Def_Foundations_ThresholdAdaptiveCost
import Definitions.Def_Foundations_ThresholdElGamalFullCPA
import Mathlib.Analysis.SpecificLimits.Normed

/-! Computational assumptions on the symmetric cipher are necessary for
word-level Exercise 22.8. A correct cipher may append exponentially many
padding bits. Recovering its raw ciphertext field with positive probability
already forces at least that many tape steps. -/
namespace Foundations.ThresholdCipherBudget
open SigabaNeo Cslib Turing ThresholdElGamalFull Filter Topology
abbrev Word := List Bool

def pad (m : Word) := MultiTapeTM.frame m ++ List.replicate (2^m.length) false
def cipher (G : Type) : ThresholdElGamalFull.Cipher G Word Word Unit :=
  ⟨fun _ _ => (),fun _ m => pure (pad m),fun _ c => MultiTapeTM.unframe c⟩

theorem correct (G : Type) (k : Unit) (m c : Word) (h : c∈(ProbComp.eval ((cipher G).encrypt k m)).support) :
    (cipher G).decrypt k c=m := by
  change c ∈ (ProbComp.eval (pure (pad m))).support at h
  rw [ProbComp.eval_pure,PMF.mem_support_pure_iff] at h
  subst c;exact MultiTapeTM.unframe_frame_append ..

theorem output_lower (m : Word) (M : Machine) (input : Word) (h : pad m∈(M.run input).support) :
    2^m.length≤M.cost := by
  have hlen := ElGamalM.length_le_time_of_mem M input (pad m) h
  have htime : M.time≤M.cost := by unfold Machine.cost;omega
  simp only [pad,List.length_append,List.length_replicate] at hlen
  omega

theorem no_uniform (C d : ℕ) (M : ℕ → Machine) (input : ℕ → Word)
    (implements : ∀ n,pad (List.replicate n false)∈((M n).run (input n)).support) :
    ∃ n,(M n).cost>C*(n+1)^d := by
  have growth := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/(2*(C+1))))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 growth
  let n := N+1
  have ratio := hN (n+1) (by dsimp [n];omega)
  have num : ((n+1 : ℕ) : ℝ)^d*(2*(C+1)) < (2:ℝ)^(n+1) := by
    change ((n+1:ℕ):ℝ)^d / (2:ℝ)^(n+1) < 1/(2*(C+1)) at ratio
    have hh := (div_lt_div_iff₀ (by positivity) (by positivity)).mp ratio
    simpa using hh
  rw [pow_succ] at num
  have small : (C:ℝ)*((n+1:ℕ):ℝ)^d < (2:ℝ)^n := by
    have hp : 0≤((n+1:ℕ):ℝ)^d := by positivity
    nlinarith
  have hn : C*(n+1)^d < 2^n := by exact_mod_cast small
  exact ⟨n,hn.trans_le (by simpa using output_lower _ (M n) (input n) (implements n))⟩

end Foundations.ThresholdCipherBudget
