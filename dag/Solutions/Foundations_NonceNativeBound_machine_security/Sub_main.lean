import Definitions.Def_Foundations_NonceNativeBound

open Foundations
open SigabaNeo Cslib NonceWordFilter NonceWordGame NonceFilteredForger
open Cslib.Crypto.Protocols.CarterWegman
open scoped ENNReal
open Foundations.NonceNativeBound

theorem solution (p : UHF.DUFParams) [NeZero p.modulus] (I : Impl UHF.sig) (duf : UHF.EpsDUF p I)
    (hn : 0 ≤ p.eps) (bits padBits n : ℕ) (J : Impl NonceMAC.sig)
    (enc : ZMod p.modulus → W) (read : W → Option (ZMod p.modulus)) (inverse : ∀ y,read (enc y)=some y)
    (pad : W → N (params p bits padBits n) → ZMod p.modulus)
    (fallback : NonceFilteredTrace.Item (params p bits padBits n) (ZMod p.modulus))
    (hs : ∀ k, k.length=p.keyLen+padBits → ∀ q : Args (params p bits padBits n),
      NonceMAC.sign (params p bits padBits n) J k q.1.val q.2.val = PMF.pure (enc (table p I bits padBits n pad k q)))
    (hv : ∀ k, k.length=p.keyLen+padBits → ∀ (q : Args (params p bits padBits n)) t,
      NonceMAC.accepts (params p bits padBits n) J k q.1.val t q.2.val =
        PMF.pure (decide (t=enc (table p I bits padBits n pad k q)))) (A : Machine 1) :
    let m := params p bits padBits n
    let a := A.machine.runOracle A.time (NonceMAC.paramsWord m)
    let B := forger enc read fallback a
    let D := nonceFnDistinguisher (uniformWord p.keyLen) (NonceHashHybrid.hash p I) B
    let F := (uniformWord padBits).map pad
    let U := Probability.PMF.uniformOfFintype (N m → ZMod p.modulus)
    prob (NonceMAC.forgeExp m J A) (·=true) ≤
      |prob (F.bind D) (·=true) - prob (U.bind D) (·=true)| + max (p.eps : ℝ) (1/(p.modulus:ℝ)) := by
  exact Foundations.NonceNativeBound.security p I duf hn bits padBits n J enc read inverse pad fallback hs hv A
