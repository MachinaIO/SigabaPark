import Definitions.Def_Foundations_NonceTagSecurity

open Foundations
open SigabaNeo Cslib NonceWordFilter NonceFilteredForger
open Cslib.Crypto.Protocols.CarterWegman
open SigabaNeo.Lattices.Algo (dec)
open NonceTagMachine (system params)
open Foundations.NonceTagSecurity

theorem solution (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig)
    (duf : UHF.EpsDUF (CarterWegman.dufParams (base bits h f lens) f h eps) H) (hn : 0 ≤ eps)
    (fallback : NonceFilteredTrace.Item (params (base bits h f lens) f) (ZMod (2^f.outLen))) (A : Machine 1) :
    let p := base bits h f lens
    let m := params p f
    let ph := CarterWegman.dufParams p f h eps
    let a := A.machine.runOracle A.time (NonceMAC.paramsWord m)
    let B := forger (CarterWegman.wordOf f.outLen) (read f.outLen) fallback a
    let D := nonceFnDistinguisher (uniformWord h) (NonceHashHybrid.hash ph H) B
    let P := (uniformWord f.keyLen).map fun k (v : N m) => pad f F k v.val
    let U := Probability.PMF.uniformOfFintype (N m → ZMod (2^f.outLen))
    prob (NonceMAC.forgeExp m (system p f h eps H F) A) (·=true) ≤
      |prob (P.bind D) (·=true) - prob (U.bind D) (·=true)| + max (eps : ℝ) (1/((2^f.outLen:ℕ):ℝ)) := by
  exact Foundations.NonceTagSecurity.security bits h f lens eps H F duf hn fallback A
