import Definitions.Def_Foundations_GaloisVariableRound

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisHashedIV GaloisPrefixBound GaloisBlockQueries GaloisLengths GaloisAdaptiveDomains GaloisFreshStream
open Foundations.GaloisVariableRound

theorem solution (t u : ℕ) (hw : t+u=128) (v : NonceBytes) (p : Packet) (g : Bits → Bits) :
    let h := bits.symm (g (fun _ => false))
    (GaloisVariableRound.operation t u hw v p).IsQueryBounded ((p.val.ct.length+15)/16+2) ∧
      eval g (GaloisVariableRound.operation t u hw v p)=GaloisVariableRound.answer t u hw h (initial h v) p (bits.symm ∘ g) := by
  exact GaloisVariableRound.round t u hw v p g
