import Definitions.Def_Foundations_NonceHashHybrid

open Foundations
open SigabaNeo Cslib Cslib.Probability HashPrediction
open Cslib.Crypto.Protocols.CarterWegman
open scoped ENNReal
open Foundations.NonceHashHybrid

theorem solution {N : Type} [Fintype N] [DecidableEq N] (p : UHF.DUFParams) [NeZero p.modulus]
    (I : Impl UHF.sig) (h : UHF.EpsDUF p I) (hn : 0 ≤ p.eps) (F : PMF (N → ZMod p.modulus))
    (a : NonceForger (Msg p.msgLens) N (ZMod p.modulus)) :
    let D := nonceFnDistinguisher (uniformWord p.keyLen) (hash p I) a
    let U := Probability.PMF.uniformOfFintype (N → ZMod p.modulus)
    prob (maskedNonceStrongGame (uniformWord p.keyLen) F (hash p I) a) (·=true) ≤
      |prob (F.bind D) (·=true) - prob (U.bind D) (·=true)| + max (p.eps : ℝ) (1/(p.modulus:ℝ)) := by
  exact Foundations.NonceHashHybrid.bound p I h hn F a
