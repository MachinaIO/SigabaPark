import Definitions.Def_Foundations_SigChallengeIDKeyedGames

open Foundations SigabaNeo SigChallengeID SigChallengeIDGuard SigChallengeIDActiveCalls SigChallengeIDSession SigChallengeIDKeyedGames

theorem Foundations.SigChallengeID.keyed_session_law
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (A : Machine ID.Attack.active.channels.length) :
    let keys := (J.machine Signature.Alg.keyGen).time
    let B := cap p (Signature.paramsWord q) n keys (J.machine Signature.Alg.sign).time
    ID.exp p (signature p q J n) ID.Attack.active A =
      (Signature.keyGen q J).bind fun k => simulate ID.Attack.active n (fun c => Signature.sign q J k.2 c)
        (fun c z => if (encodeTuple [ID.paramsWord p,k.1,c,z]).length≤B then Signature.verify q J k.1 c z
          else PMF.pure []) A (encodeTuple [ID.paramsWord p,k.1]) := by
  sorry
