import Definitions.Def_Foundations_GaloisCounterSchedule

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
open Foundations.GaloisCounterSchedule

theorem Foundations.GaloisCounterSchedule.runtime_counter_list (B L : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) :
    (machine B L).run (encodeTuple [PRF.funWord key,bytes v.val])=PMF.pure
      (encodeTuple ((List.range (L+1)).map fun j => PRF.funWord (offset (initial (bits.symm key) v) j))) := by
  sorry
