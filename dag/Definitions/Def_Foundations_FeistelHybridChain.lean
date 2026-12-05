import Definitions.Def_Foundations_FeistelAdaptiveHybrid

namespace Foundations.FeistelHybridChain
open SigabaNeo Cslib Crypto.LubyRackoff FeistelThreeGame FeistelAdaptiveHybrid
open FeistelKeyHybrid (Keys Table)
open FeistelHybridSecurity (Tables)
open Probability.PMF (uniformOfFintype)

noncomputable def H (u s k n : ℕ) (I : Impl PRF.sig) (A : Machine 1) (r : ℕ) :=
  (uniformOfFintype (Keys k)).bind fun a => (uniformOfFintype (Tables n)).bind fun t =>
    observe u k n A (fun i => if i.val<r then t i else round s k n I (a i))

theorem left (u s k n : ℕ) (I : Impl PRF.sig) (A : Machine 1) (j : Fin 3) :
    (uniformOfFintype (Keys k)).bind (fun keys => stage u s k n I j keys A
      ((uniformOfFintype (BitString k)).map (round s k n I)))=H u s k n I A j.val := by
  unfold H stage
  simp only [PMF.bind_map,Function.comp_apply]
  conv_rhs => rw [Probability.PMF.bind_uniformOfFintype_update j]
  conv_lhs => rw [PMF.bind_comm]
  congr 1;funext a
  congr 1;funext keys
  dsimp only [Function.comp_apply]
  congr 1;funext t
  apply congrArg (observe u k n A)
  funext i
  by_cases e : i=j
  · subst i;simp [family]
  · simp [family,e,Function.update_of_ne e]

theorem right (u s k n : ℕ) (I : Impl PRF.sig) (A : Machine 1) (j : Fin 3) :
    (uniformOfFintype (Keys k)).bind (fun keys => stage u s k n I j keys A (uniformOfFintype (Table n)))=H u s k n I A (j.val+1) := by
  unfold H stage
  congr 1;funext keys
  conv_rhs => rw [Probability.PMF.bind_uniformOfFintype_update j]
  congr 1;funext v
  congr 1;funext t
  apply congrArg (observe u k n A)
  funext i
  by_cases e : i=j
  · subst i;simp [family]
  · have le : i.val<j.val+1 ↔ i<j := by have := fun h => e (Fin.ext h);change i.val<j.val+1 ↔ i.val<j.val;omega
    simp [family,e,le,Function.update_of_ne e]

theorem start (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I) (A : Machine 1) :
    H u s k n I A 0=((BlockCipher.bcExp (bcParams u k n)
      (BlockCipher.realPerm (bcParams u k n) (FeistelThreeTape.impl u s k n I)) A).map FeistelNativeGame.bit) := by
  rw [FeistelNativeGame.real _ _ _ _ _ hf,Crypto.PRF.eval_realExperiment]
  simp only [H,Nat.not_lt_zero,ite_false,PMF.bind_const];rfl

theorem finish (u s k n : ℕ) (I : Impl PRF.sig) (A : Machine 1) :
    H u s k n I A 3=ProbComp.eval (Crypto.PRF.multiKeyIdealExperiment (feistel3MultiKeyAdversary (observer u k n A))) := by
  rw [eval_multiKeyIdealExperiment_feistel3MultiKeyAdversary]
  simp only [H,Fin.isLt,ite_true,PMF.bind_const];rfl

theorem score (g : PMF Bool) : (Crypto.Game.succProbability g : ℝ)=prob g (·=true) := by
  unfold prob
  rw [show {x : Bool | x=true}={true} from rfl,PMF.toOuterMeasure_apply_singleton]
  rfl

theorem observe_bit (m : PMF (List Bool × Unit)) : prob (m.map FeistelNativeGame.bit) (·=true)=outputsOne m := by
  unfold prob outputsOne
  rw [PMF.toOuterMeasure_map_apply];congr 2;ext z;simp [FeistelNativeGame.bit,Set.preimage]

theorem bound (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (A : Machine 1) (Q : ℕ) (hQ : (A.machine.runOracle A.time (BlockCipher.paramsWord (bcParams u k n))).IsQueryBounded Q) :
    let p := bcParams u k n
    let B := FeistelThreeTape.impl u s k n I
    let pf := params s k n
    ∃ (j : Fin 3) (a : Keys k), let R := D u s k n I a j A
      R.cost≤factor u s k n I a j A*A.cost ∧
      |CBC.bcAdv p B A| ≤
        3*|outputsOne (PRF.prfExp pf (PRF.realFun pf I) R)-outputsOne (PRF.prfExp pf (PRF.idealFun pf) R)|+
        (2*(Q.choose 2 : ℝ)*(2^n : ℝ)⁻¹+(Q.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2) := by
  classical
  intro p B pf
  let g := fun r => prob (H u s k n I A r) (·=true)
  let adv := fun (j : Fin 3) (a : Keys k) =>
    let R := D u s k n I a j A
    |outputsOne (PRF.prfExp pf (PRF.realFun pf I) R)-outputsOne (PRF.prfExp pf (PRF.idealFun pf) R)|
  have hop (j : Fin 3) : ∃ a, |g j.val-g (j.val+1)|≤adv j a := by
    obtain ⟨a,_,h⟩ := gap u s k n I hn hf j A
    rw [left,right] at h
    exact ⟨a,h⟩
  choose keys hk using hop
  obtain ⟨j,_,best⟩ := Finset.univ.exists_max_image (fun j => adv j (keys j)) Finset.univ_nonempty
  refine ⟨j,keys j,cost ..,?_⟩
  have hs (i : Fin 3) := (hk i).trans (best i (Finset.mem_univ _))
  have h0 : |g 0-g 1|≤adv j (keys j) := hs 0
  have h1 : |g 1-g 2|≤adv j (keys j) := hs 1
  have h2 : |g 2-g 3|≤adv j (keys j) := hs 2
  have calls : (observer u k n A).IsQueryBounded Q := by
    unfold observer;rw [←bind_pure_comp]
    exact OracleComp.IsCostBounded.bind ((codec n).isQueryBounded_adapt hQ) (fun _ => .pure _ 0)
  have stat := advantage_feistel3RandomRounds_prpIdealExperiment_le calls
  rw [Crypto.Game.coe_advantage,score,score,← finish u s k n I A,← FeistelNativeGame.ideal,observe_bit] at stat
  let h := outputsOne (BlockCipher.bcExp p (BlockCipher.idealPerm p) A)
  have stat' : |g 3-h|≤2*(Q.choose 2 : ℝ)*(2^n : ℝ)⁻¹+(Q.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2 := by simpa [g,h,p] using stat
  have first : g 0=outputsOne (BlockCipher.bcExp p (BlockCipher.realPerm p B) A) := by dsimp only [g];rw [start _ _ _ _ _ hf,observe_bit]
  change |outputsOne (BlockCipher.bcExp p (BlockCipher.realPerm p B) A)-h|≤3*adv j (keys j)+_
  rw [←first]
  linarith [abs_sub_le (g 0) (g 1) h,abs_sub_le (g 1) (g 2) h,abs_sub_le (g 2) (g 3) h]

end Foundations.FeistelHybridChain
