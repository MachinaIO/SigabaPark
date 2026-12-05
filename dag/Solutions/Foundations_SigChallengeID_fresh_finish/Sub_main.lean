import Definitions.Def_Foundations_SigChallengeIDActiveCalls

open Foundations SigabaNeo SigChallengeID SigChallengeIDActiveCalls SigChallengeIDGuard

theorem solution
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n∈q.msgLens) (vk sk : W) (hk : vk.length ≤ (J.machine Signature.Alg.keyGen).time)
    (s : ID.GameState) (i : ℕ) (c z : W) (hc : c.length=n) (hw : s.won=false)
    (hi : s.verifiers.getD i none = some (c,true)) (signed : List (W × W))
    (newMsg : c ∉ signed.map Prod.fst) :
    let B := cap p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time (J.machine Signature.Alg.sign).time
    (ID.oracle p (signature p q J n) ID.Attack.active vk sk (5,encodeTuple [unary i,z]) s).map
      (fun r => r.2.won) =
    if (encodeTuple [ID.paramsWord p,vk,c,z]).length≤B then
      (Signature.verify q J vk c z).map (fun b => decide (Signature.IsMsg q c ∧
        b=[true] ∧ c ∉ signed.map Prod.fst)) else PMF.pure false := by
  exact sig_finish p q J n hn vk sk hk s i c z hc hw hi signed newMsg
