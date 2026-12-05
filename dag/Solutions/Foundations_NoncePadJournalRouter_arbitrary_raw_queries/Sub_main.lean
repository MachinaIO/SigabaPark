import Definitions.Def_Foundations_NoncePadJournalRouter

open SigabaNeo Cslib Foundations Foundations.NoncePadJournalJob
open Foundations.NoncePadJournalRouter

theorem solution (p : NonceMAC.Params) (T : ℕ) (b : Bool) (q : W) (hq : q.length≤T) :
    (machine p T b).run q=PMF.pure (route p b q).wire := by
  exact Foundations.NoncePadJournalRouter.law p T b q hq
