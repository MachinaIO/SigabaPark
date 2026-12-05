import Definitions.Def_Foundations_SealedTagTrialCap

open Foundations
open SigabaNeo Tape Tape.Prog GlueP GGMHM ElGamalM EtMR
open SealedTagOneSignature (W History)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagTrialCap

theorem solution (p : MAC.Params) (B H : ℕ) (m : W) (rs : History) (hm : m.length≤B) (hs : (state rs).length≤B)
    (hd : SealedTagSigningGate.dummyLen p≤B) :
    (machine p B H).run (encodeTuple [state rs,m])=PMF.pure (encodeTuple [state rs,message p H m rs]) := by
  exact SealedTagTrialCap.capped p B H m rs hm hs hd
