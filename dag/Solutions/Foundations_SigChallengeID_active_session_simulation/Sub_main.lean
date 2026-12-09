import Definitions.Def_Foundations_SigChallengeIDSession

open Foundations SigabaNeo SigChallengeID SigChallengeIDActiveCalls SigChallengeIDSession SigChallengeIDGuard

theorem solution
    (p : ID.Params) (pw : W) (n keys : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (atk : ID.Attack) (he : atk.eavesdrop=false) (vk sk : W) (hk : sk.length≤keys) (hvlen : vk.length≤keys)
    (A : Machine atk.channels.length) (input : W) :
    let B := cap p pw n keys S.time
    let I := impl p pw n B G S V hv
    A.runWith (fun q => ID.oracle p I atk vk sk (atk.channels.get q.1,q.2)) input {} =
      simulate atk n (fun c => output S (encodeTuple [pw,sk,c]))
        (fun c z => if (encodeTuple [ID.paramsWord p,vk,c,z]).length≤B then output V (encodeTuple [pw,vk,c,z])
          else PMF.pure []) A input := by
  exact simulation p pw n keys G S V hv atk he vk sk hk hvlen A input
