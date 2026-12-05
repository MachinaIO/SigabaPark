import Definitions.Def_Foundations_NoncePadIdealTable

open SigabaNeo Cslib Foundations Foundations.NonceWordFilter Foundations.NonceFilteredForger Cslib.Crypto.Protocols.CarterWegman
open Foundations.NoncePadIdealTable

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :
    let m := NonceTagMachine.params p f
    let D := NoncePadFiltered.machine p f h eps H A
    let B := adapt (p:=m) (CarterWegman.wordOf f.outLen) (A.machine.runOracle A.time (NonceMAC.paramsWord m)) []
    (PRF.prfExp f (PRF.idealFun f) D).map (fun z => MAC.Accepts z.1)=
      (uniformWord h).bind fun k =>
        (Probability.PMF.uniformOfFintype (N m → ZMod (2^f.outLen))).bind fun g =>
          let t := fun q : Args m => sign (NonceTagSecurity.hash p f h eps H) k (g q.2) q.1
          (evaluate t B).map (NonceWordGame.score (CarterWegman.wordOf f.outLen) t) := by
  exact Foundations.NoncePadIdealTable.view p f h eps H A
