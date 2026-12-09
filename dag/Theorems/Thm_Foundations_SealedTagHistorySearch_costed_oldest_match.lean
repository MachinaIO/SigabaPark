import Definitions.Def_Foundations_SealedTagHistorySearch

open Foundations
open Cslib Turing SigabaNeo Tape Tape.Prog ElGamalM GlueP GGMHM SealedTagOneSignature
open SealedTagRecordTape (privateWord)
open Foundations.SealedTagHistorySearch

theorem Foundations.SealedTagHistorySearch.costed_oldest_match : ∃ K : ℕ, K=GGMHM.KM*256^2 ∧ ∀ (B j : ℕ) (rs : History) (iv : W),
    iv.length≤B → rs.length≤j → (∀ r∈rs,(privateWord r).length≤B) →
    (SealedTagHistorySearch.machine B j).run (encodeTuple [iv,packed rs])=PMF.pure (answer iv rs []) ∧
    (SealedTagHistorySearch.machine B j).cost≤K*(B+1)^2*(j+1)^2 := by
  sorry
