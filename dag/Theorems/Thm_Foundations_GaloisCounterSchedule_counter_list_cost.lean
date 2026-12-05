import Definitions.Def_Foundations_GaloisCounterSchedule

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
open Foundations.GaloisCounterSchedule

theorem Foundations.GaloisCounterSchedule.counter_list_cost : ∃ K : ℕ,K=500000*(KM*110000^2)*((KM+6*3^42*65*241)*4096^2) ∧ ∀ B L,(GaloisCounterSchedule.machine B L).cost≤K*(B+1)^4*(L+1)^2 := by
  sorry
