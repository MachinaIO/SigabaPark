import Definitions.Def_Foundations_SigChallengeIDPrimitiveWitness

open Foundations SigabaNeo SigChallengeIDActiveCalls SigChallengeIDExtraction SigChallengeIDExtractedGame SigChallengeIDPrimitiveWitness

theorem solution
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (hn : n∈q.msgLens)
    (vk : W) (hk : vk.length≤(J.machine Signature.Alg.keyGen).time) (s : State)
    (valid : Valid p (signature p q J n) n vk s) (signed : List (W × W))
    (log : ∀ r ∈ signed,r.1 ∈ s.1.past) :
    ∃ c z, s.2=some (c,z) ∧ Signature.verify q J vk c z=PMF.pure [true] ∧
      Signature.Wins q (some (c,z),signed,[true]) := by
  exact sig_wins p q J n hn vk hk s valid signed log
