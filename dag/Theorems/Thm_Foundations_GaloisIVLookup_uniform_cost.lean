import Definitions.Def_Foundations_GaloisIVLookup

open Foundations
open Cslib Turing SigabaNeo Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisHashedIV GaloisBlockQueries GaloisSerializedDigest GaloisConcreteField GaloisPolynomial
open GaloisIVScheduleTape (W dispatch branch)
open Foundations.GaloisIVLookup

theorem Foundations.GaloisIVLookup.uniform_cost : ∃ K : ℕ,K=314*(baseK+2)^2*baseK ∧ ∀ B j,(GaloisIVLookup.machine B j).cost≤K*(B+1)^12 := by
  sorry
