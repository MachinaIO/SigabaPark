import Definitions.Def_Foundations_IDRelayGame
import Definitions.Def_Foundations_GQIDVerifier
import Definitions.Def_Foundations_SigmaReplayCutoff
/-! # Compiling fixed-challenge public simulation into the adaptive transcript relay
The supplied simulator consumes the challenge followed by the parameter header
and public key, and emits a complete serialized conversation. The compiler
samples the challenge itself, independently of the adversary and secret key. -/
namespace Foundations.IDFixedChallengeRelay
open SigabaNeo SigabaNeo.Tape.Prog Cslib RSAHashStages ShamirRoot RSAHashWires
open scoped ENNReal
abbrev W := List Bool
noncomputable def publicSampler (P w h : ℕ) (S : Machine) :=
  (save [P,w] (.literal []) (SigmaORView.coins h)).M.andThenLin S
theorem sampled (p : ID.Params) (vk : W) (h : ℕ) (S : Machine) :
    (publicSampler (ID.paramsWord p).length vk.length h S).run (IDRelayGame.input p vk)=
      (uniformWord h).bind fun c => S.run (encodeTuple [c,ID.paramsWord p,vk]) := by
  have a := GQTape.save_law [(ID.paramsWord p).length,vk.length] (.literal []) (SigmaORView.coins h)
    [ID.paramsWord p,vk] rfl
  change _=((SigmaORView.coins h).M.run []).map _ at a
  rw [SigmaORView.coins_run] at a
  rw [publicSampler,Machine.run_andThenLin,IDRelayGame.input,a,PMF.bind_map]
  rfl
theorem reduction (p : ID.Params) (I : Impl ID.sig) (w h : ℕ) (S : Machine) (δ : ℝ≥0∞)
    (honest : W → W → W → PMF W)
    (width : ∀ a∈(ID.gen p I).support,a.1.length=w)
    (law : ∀ a∈(ID.gen p I).support,IDTranscript.transcript p I a.1 a.2=
      (uniformWord h).bind (honest a.1 a.2))
    (fixed : ∀ a∈(ID.gen p I).support,∀ c : W,c.length=h →
      IDTranscriptError.Close (honest a.1 a.2 c) (S.run (encodeTuple [c,ID.paramsWord p,a.1])) δ)
    (A : Machine 4) (event : Set (W × ID.GameState)) :
    let M := publicSampler (ID.paramsWord p).length w h S
    let N := SigmaShares.limbs2 (ID.paramsWord p).length w
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event≤
      (ID.exp p I ID.Attack.direct (IDRelayTape.wrapper M N (IDRelayGame.replyLimit I M) A)).toOuterMeasure event+A.time*δ := by
  dsimp only
  apply IDRelayGame.reduction
  · intro a ha
    simp [IDRelayGame.input,enc_len,bytes,SigmaShares.limbs2,width a ha];omega
  · intro a ha
    rw [law a ha,←width a ha,sampled]
    intro f hf
    open SigmaReplayCutoff in
      change mean _ f≤mean _ f+δ
      rw [mean_bind,mean_bind,←mean_const (uniformWord h) δ,←mean_add]
      exact mean_mono _ _ _ fun c hc =>
        fixed a ha c (BitString.length_of_mem_support_uniformList hc) f hf
end Foundations.IDFixedChallengeRelay
