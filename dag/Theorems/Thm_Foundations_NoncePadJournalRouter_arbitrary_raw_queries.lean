import Definitions.Def_Foundations_NoncePadJournalRouter

open SigabaNeo Cslib Foundations Foundations.NoncePadJournalJob
open Foundations.NoncePadJournalRouter

theorem Foundations.NoncePadJournalRouter.arbitrary_raw_queries (p : NonceMAC.Params) (T : ℕ) (b : Bool) (q : W) (hq : q.length≤T) :
    (machine p T b).run q=PMF.pure (route p b q).wire := by
  sorry
