import Definitions.Def_Foundations_NonceStrideChallenger

open Foundations SigabaNeo Cslib Foundations.NonceCounterWire Foundations.NonceCounterSchedule.Game Foundations.NonceSealTape Foundations.NonceStrideChallenger

theorem solution (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (hn : 2^v*L≤2^F.inLen) (hm : 0 < F.outLen)
    (b : Bool) (A : Machine 1) (law : PMF (W → PMF W)) (hw : ∀ g∈law.support,PRFMAC.DetFun F.inLen F.outLen g) :
    PRF.prfExp F law (machine p F v L b A) = (hybrid (params p v) F L hn law b A).map (fun z => (z.1,())) := by
  exact NonceStrideChallenger.game p F v L hn hm b A law hw
