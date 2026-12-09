import Definitions.Def_Foundations_SaltedCommitTape

open Foundations Foundations.SaltedCommitTape SigabaNeo
open Foundations.NonceSealTape (W)

theorem Foundations.SaltedCommitTape.raw_commitment_routing (p : TCRHash.Params) (N : ℕ) (s q : W) (hs : s.length≤N) (hq : q.length≤N)
    (hd : (dummy p).length≤N) :
    (machine p N).run (encodeTuple [s,q])=PMF.pure (packet p s q) := by
  sorry
