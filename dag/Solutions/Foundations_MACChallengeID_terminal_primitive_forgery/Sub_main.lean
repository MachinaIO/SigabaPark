import Definitions.Def_Foundations_SigChallengeIDPrimitiveWitness

open Foundations SigabaNeo SigChallengeIDActiveCalls SigChallengeIDExtraction SigChallengeIDExtractedGame SigChallengeIDPrimitiveWitness

theorem solution
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (hn : n∈q.msgLens)
    (k : W) (hk : k.length=q.keyLen) (s : State) (valid : Valid p (mac p q J n) n k s)
    (signed : List (W × W)) (log : ∀ r ∈ signed,r.1 ∈ s.1.past) :
    ∃ c z, s.2=some (c,z) ∧ MAC.forgeryWins q J k signed (encodeTuple [c,z])=PMF.pure true := by
  exact mac_wins p q J n hn k hk s valid signed log
