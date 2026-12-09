import Definitions.Def_Foundations_FeistelHybridExperiment

namespace Foundations.FeistelHybridSecurity
open SigabaNeo Cslib Crypto.LubyRackoff FeistelThreeGame FeistelThreeTape
open FeistelHybridRounds (oracle)
open FeistelHybridChallenger (machine factor)
open FeistelHybridExperiment (lift)
open FeistelNativeGame (bit)
abbrev Tables (n : ℕ) := Fin 3 → BitString n → BitString n

noncomputable def experiment (u k n : ℕ) (D : Machine 3) (law : PMF (Tables n)) : PMF Bool :=
  law.bind fun F => (D.runWith (oracle (lift F)) (BlockCipher.paramsWord (bcParams u k n)) ()).map bit

noncomputable def keyed (s k n : ℕ) (I : Impl PRF.sig) : PMF (Tables n) :=
  (Probability.PMF.uniformOfFintype (Fin 3 → BitString k)).map fun keys i => round s k n I (keys i)

theorem real (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (A : Machine 1) :
    experiment u k n (machine n A) (keyed s k n I)=ProbComp.eval
      (Crypto.PRP.realExperiment (feistel3Cipher (round s k n I)) (observer u k n A)) := by
  rw [experiment,keyed,PMF.bind_map,Crypto.PRF.eval_realExperiment]
  congr 1
  funext a
  exact (FeistelHybridExperiment.observed u k n hn _ A).2

theorem ideal (u k n : ℕ) (hn : 0<n) (A : Machine 1) :
    experiment u k n (machine n A) (Probability.PMF.uniformOfFintype (Tables n))=ProbComp.eval
      (Crypto.PRF.multiKeyIdealExperiment (feistel3MultiKeyAdversary (observer u k n A))) := by
  rw [experiment,eval_multiKeyIdealExperiment_feistel3MultiKeyAdversary]
  congr 1
  funext a
  exact (FeistelHybridExperiment.observed u k n hn a A).2

theorem bound (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I) (A : Machine 1) :
    let p := bcParams u k n
    let B := impl u s k n I
    let D := machine n A
    D.cost≤factor n*A.cost ∧
    (Crypto.Game.advantage ((BlockCipher.bcExp p (BlockCipher.realPerm p B) A).map bit)
      ((BlockCipher.bcExp p (BlockCipher.idealPerm p) A).map bit) : ℝ) ≤
      (Crypto.Game.advantage (experiment u k n D (keyed s k n I))
        (experiment u k n D (Probability.PMF.uniformOfFintype (Tables n))) : ℝ) +
      (2*(A.time.choose 2 : ℝ)*(2^n : ℝ)⁻¹ + (A.time.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2) := by
  dsimp only
  refine ⟨FeistelHybridChallenger.cost ..,?_⟩
  rw [FeistelNativeGame.real u s k n I hf,FeistelNativeGame.ideal,real u s k n I hn,ideal u k n hn]
  have h := advantage_feistel3RandomRounds_prpIdealExperiment_le (FeistelThreeGame.calls u k n A)
  exact Crypto.Game.coe_advantage_triangle_add _ _ _ le_rfl (by simpa using h)

end Foundations.FeistelHybridSecurity
