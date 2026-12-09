import Definitions.Def_Foundations_CMACMultiblockWire

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACMultiblock (Msg blocks tag)
open Foundations.CMACMultiblockWire

theorem solution {n L : ℕ} (hn : 0<n) (r : W) (a : Tree (Msg n L) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) (F : PMF (Block n → Block n)) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (Msg n L → Block n)
    let win := fun (D : PMF (Block n → Block n)) => prob (D.map fun g => (transcript g (test r a)).1) (·=true)
    (∀ g,(transcript g (test r a)).2.length≤1+(L+2)*Q) ∧
    |prob (F.map (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn (r++[true]) (CBCFixedInputs.raw g) (word q) n)) a).1)) (·=true)-
      prob (R.map (fun h => (transcript h a).1)) (·=true)|≤
      |win F-win U|+((Q+1:ℕ):ℝ)^2*((L+2:ℕ):ℝ)^2/(2*2^n) := by
  exact Foundations.CMACMultiblockWire.bound hn r a Q limit F
