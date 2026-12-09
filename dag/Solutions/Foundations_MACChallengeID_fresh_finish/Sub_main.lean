import Definitions.Def_Foundations_SigChallengeIDActiveCalls

open Foundations SigabaNeo SigChallengeID SigChallengeIDActiveCalls SigChallengeIDGuard

theorem solution
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ)
    (hn : n∈q.msgLens) (k : W) (hk : k.length=q.keyLen) (s : ID.GameState) (i : ℕ) (c z : W)
    (hc : c.length=n) (hw : s.won=false) (hi : s.verifiers.getD i none = some (c,true))
    (signed : List (W × W)) (newPair : (c,z) ∉ signed) :
    let B := cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    (ID.oracle p (mac p q J n) ID.Attack.weakActive k k (5,encodeTuple [unary i,z]) s).map
      (fun r => r.2.won) =
    if (encodeTuple [ID.paramsWord p,k,c,z]).length≤B then
      MAC.forgeryWins q J k signed (encodeTuple [c,z]) else PMF.pure false := by
  exact mac_finish p q J n hn k hk s i c z hc hw hi signed newPair
