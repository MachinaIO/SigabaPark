import Definitions.Def_Foundations_GaloisReservedGame

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisLaneCoupling GaloisBlockQueries GaloisHashedIV GaloisVariableTranscript
open GaloisPolynomial GaloisConcreteField GaloisAdaptiveDomains
open Foundations.GaloisReservedGame

theorem Foundations.GaloisReservedGame.private_key_coupling {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :
    (uniformOfFintype (Bits → Bits)).bind (fun g =>
      let h := bits.symm (g zeroBits)
      (stopped h ask (GaloisLaneSecurity.actual t u hw g) q [] [none]).map (h,·)) =
    (uniformOfFintype R).bind (fun h => (stopped h ask (ideal t u hw) q [] [none]).map (h,·)) := by
  sorry
