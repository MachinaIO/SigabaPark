import Definitions.Def_Foundations_SealedTagTrialSpace

open Foundations
open SigabaNeo Cslib Tape.Prog
open SealedTagOneSignature (History Row W record wire)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open SealedTagRecordTape (privateWord)
open Foundations.SealedTagTrialSpace

theorem solution (p : MAC.Params) (H T R v n t j : ℕ) (m a : W) (rs : History) (hm : m.length≤T)
    (hs : Safe H (rowCap T R v n t) n rs) (z : W × History)
    (hz : z∈(SealedTagTrialExchange.result p v n t j R (SealedTagTrialCap.message p H m rs) rs a).support) :
    Safe H (rowCap T R v n t) n z.2 ∧ z.1.length≤rowCap T R v n t := by
  exact SealedTagTrialSpace.advance p H T R v n t j m a rs hm hs z hz
