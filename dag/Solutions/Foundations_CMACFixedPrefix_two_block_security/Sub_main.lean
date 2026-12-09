import Definitions.Def_Foundations_CMACFixedPrefix

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACPrefixPair (tag patch)
open Foundations.CMACFixedPrefix

theorem solution {n : ℕ} (hn : 0<n) (r : W) (hr : r.length+1=n) (z : Block n) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let t := test z (CMACMaskPermutation.mask r) a
    let tags := F.map (fun g x => PRF.wordFun n (CMACCallerCorrect.tag n hn (r++[true])
      (CBCFixedInputs.raw g) (message z x) n))
    let win := fun (H : PMF (Block n → Block n)) b => prob (H.map fun f => (transcript f b).1) (·=true)
    (∀ g,(transcript g t).2.length≤Q+2) ∧
      |win tags a-win U a|≤|win F t-win U t|+2*(Q:ℝ)/2^n := by
  exact Foundations.CMACFixedPrefix.bound hn r hr z F a Q limit
