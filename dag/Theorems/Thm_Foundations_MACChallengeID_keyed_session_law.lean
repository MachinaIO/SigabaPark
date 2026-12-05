import Definitions.Def_Foundations_SigChallengeIDKeyedGames

open Foundations SigabaNeo SigChallengeID SigChallengeIDGuard SigChallengeIDActiveCalls SigChallengeIDSession SigChallengeIDKeyedGames

theorem Foundations.MACChallengeID.keyed_session_law
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ)
    (A : Machine ID.Attack.weakActive.channels.length) :
    let B := cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    ID.exp p (mac p q J n) ID.Attack.weakActive A =
      (uniformWord q.keyLen).bind fun k => simulate ID.Attack.weakActive n (fun c => MAC.sign q J k c)
        (fun c z => if (encodeTuple [ID.paramsWord p,k,c,z]).length≤B then MAC.verify q J k c z
          else PMF.pure []) A (encodeTuple [ID.paramsWord p,[]]) := by
  sorry
