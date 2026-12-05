import Definitions.Def_Foundations_GaloisLaneCoupling

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisPolynomial GaloisConcreteField GaloisBlockQueries GaloisPrefixBound GaloisHashedIV GaloisAdaptiveDomains GaloisVariableTranscript
open Foundations.GaloisLaneCoupling

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :
    (uniformOfFintype (Bits → Bits)).bind (fun g =>
      let h := bits.symm (g zeroBits)
      stopped h ask (fun v p => PMF.pure (GaloisVariableRound.answer t u hw h (initial h v) p (bits.symm ∘ g)))
        q [] [hi zeroBits]) =
    (uniformOfFintype R).bind (fun h => stopped h ask (ideal t u hw) q [] [hi zeroBits]) := by
  exact GaloisLaneCoupling.starts u hw ask q
