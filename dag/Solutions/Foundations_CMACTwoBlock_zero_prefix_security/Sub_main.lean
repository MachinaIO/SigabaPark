import Definitions.Def_Foundations_CMACTwoBlock

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACOneBlockSecurity (test tag)
open CMACShiftFibre (shift)
open Foundations.CMACTwoBlock

theorem solution {n : ℕ} (hn : 0<n) (r : W) (hr : r.length+1=n) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let t := test (shift r) a
    let tags := F.map (fun g x => PRF.wordFun n (CMACCallerCorrect.tag n hn (r++[true])
      (CBCFixedInputs.raw g) (message x) n))
    let win := fun (H : PMF (Block n → Block n)) b => prob (H.map fun f => (transcript f b).1) (·=true)
    (∀ g,(transcript g t).2.length≤Q+1) ∧
      |win tags a-win U a|≤|win F t-win U t|+(Q:ℝ)*2/2^n := by
  exact Foundations.CMACTwoBlock.bound hn r hr F a Q limit
