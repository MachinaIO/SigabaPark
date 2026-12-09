import Definitions.Def_Foundations_SigncryptionSenderCheck

open Foundations Foundations.SigncryptionSenderCheck SigabaNeo
open Foundations.GenericThresholdSig (Word)

theorem Foundations.SigncryptionSenderCheck.raw_sender_check (H : ℕ) (d out : Word) (hd : d.length ≤ H) (ho : out.length ≤ H) :
    (machine H).run (encodeTuple [out,d]) = PMF.pure (encodeTuple [opened d out]) := by
  sorry
