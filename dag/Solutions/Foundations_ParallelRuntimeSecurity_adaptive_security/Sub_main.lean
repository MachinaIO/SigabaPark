import Definitions.Def_Foundations_ParallelRuntimeSecurity

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open ParallelMACGame (Msg masked run)
open ParallelRuntimeSession (play)
open Foundations.ParallelRuntimeSecurity

theorem solution {K J : Type} {p L : ℕ} [Fact p.Prime] (t w n : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (index : Fin L ↪ ZMod p) (innerKeys : PMF K) (outerKeys : PMF J) (H : K → Machine) (E : J → Machine)
    (f : K → Block w → Block n) (g : J → Block n → Block n)
    (hf : ∀ i y,(H i).run y=PMF.pure (PRF.funWord (f i (PRF.wordFun w y))))
    (hg : ∀ j y,(E j).run (PRF.funWord y)=PMF.pure (PRF.funWord (g j y)))
    (a : Tree (Msg p L) (Block n)) (Q : ℕ) (limit : ∀ h,(transcript h a).2.length≤Q) :
    let F := innerKeys.map (fun i u => f i (PRF.wordFun w (ParallelOffsetRelay.word w u)))
    let G := outerKeys.map g
    let U := Probability.PMF.uniformOfFintype (ZMod p → Block n)
    let V := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (Msg p L → Block n)
    let win := fun G' F' => prob (run G' (masked index F') a) (·=true)
    let draw := BonehBoyen.Sampler.machine p t 0
    let session := (draw.run []).bind (ParallelMaskDraw.resume fun k : ZMod p =>
      outerKeys.bind fun j => innerKeys.bind fun i => play w n index k (H i) (E j) a)
    |prob session (·=true)-prob (R.map fun h => (transcript h a).1) (·=true)| ≤
      (p:ℝ)/2^t + (|win G F-win V F|+|win V F-win V U|+((Q*L).choose 2:ℝ)/p+(Q.choose 2:ℝ)/2^n) := by
  exact Foundations.ParallelRuntimeSecurity.bound t w n hw room index innerKeys outerKeys H E f g hf hg a Q limit
