import Definitions.Def_Foundations_GaloisJournalDriver

open Foundations
open SigabaNeo Cslib Turing Tape.Prog EtMR
open GaloisRuntimeStream (W)
open GaloisJournalJob (needle delta)
open GaloisJournalPort (Params result Inv joint)
open Foundations.GaloisJournalDriver

theorem solution (s k B L t : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (GaloisBlockIntegrity.params s k) I)
    (hs : BlockCipher.Secure (GaloisBlockIntegrity.params s k) I) (A : Machine 1) (x : W) :
    let experiment := fun g : GaloisBlockQueries.Bits → GaloisBlockQueries.Bits => game B L t A x (SealedTagWideSecurity.guarded g)
    IndistBits s (budget B L t A x) (outputsOne ((GaloisBlockIntegrity.keyed s k I).bind experiment))
      (outputsOne (GaloisBlockIntegrity.permutations.bind experiment)) := by
  exact GaloisJournalDriver.security s k B L t I hc hs A x
