import Definitions.Def_Foundations_SigChallengeIDNativeCost

/-! # Polynomial costs in public input lengths, primitive cost, and attacker cost -/
namespace Foundations.SigChallengeIDReductionCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MerkleBounds
open GlueP ElGamalM GGMHM
open SigChallengeIDControlPorts (W)

structure Mac where
  p : ID.Params
  q : MAC.Params
  J : Impl MAC.sig
  n : ℕ
  A : Machine 5

structure Sig where
  p : ID.Params
  q : Signature.Params
  J : Impl Signature.sig
  n : ℕ
  A : Machine 5

noncomputable def Mac.size (x : Mac) := (ID.paramsWord x.p).length+(MAC.paramsWord x.q).length+
  x.q.keyLen+x.n+MAC.cost x.J+x.A.cost
noncomputable def Sig.size (x : Sig) := (ID.paramsWord x.p).length+(Signature.paramsWord x.q).length+
  x.n+Signature.cost x.J+x.A.cost

local macro "cert" : tactic => `(tactic|
  repeat' first
    | (with_reducible assumption)
    | (with_reducible exact MerkleBounds.const _)
    | (with_reducible apply Poly.add)
    | (with_reducible apply Poly.mul)
    | (with_reducible apply Poly.pow))

theorem mac : Poly Mac.size (fun x => (MACChallengeIDNativeGame.adversary x.p x.q x.J x.n x.A).cost) := by
  have hp : Poly Mac.size (fun x => (ID.paramsWord x.p).length) := linear fun x => by unfold Mac.size;omega
  have hq : Poly Mac.size (fun x => (MAC.paramsWord x.q).length) := linear fun x => by unfold Mac.size;omega
  have hn : Poly Mac.size Mac.n := linear fun x => by unfold Mac.size;omega
  have hk : Poly Mac.size (fun x => x.q.keyLen) := linear fun x => by unfold Mac.size;omega
  have hl : Poly Mac.size (fun x => (x.J.machine MAC.Alg.sign).time) := linear fun x => by unfold Mac.size MAC.cost;omega
  have ha : Poly Mac.size (fun x => x.A.cost) := linear fun x => by unfold Mac.size;omega
  have hb : Poly Mac.size (fun x => MACChallengeIDNativeGame.bound x.p x.q x.J x.n) := by
    dsimp only [MACChallengeIDNativeGame.bound,SigChallengeIDActiveCalls.cap];cert
  have hc : Poly Mac.size (fun x => MACChallengeIDCachedGame.cutoff x.p x.q.keyLen (MACChallengeIDNativeGame.bound x.p x.q x.J x.n)) :=
    hb.of_le fun x => Nat.sub_le ..
  have ht : Poly Mac.size (fun x => (MACChallengeIDNativeGame.host x.p x.q x.J x.n x.A).cost) := by
    apply SigChallengeIDNativeCost.host _ _ _ _ _ _ _ _ hp hn hl _ hq hb ha
    simp only [PRFMAC.length_two,List.length_nil];cert
  exact SigChallengeIDNativeCost.submission _ _ (SigChallengeIDNativeCost.cached _ _ _ ht hl hc) (hl.add (const 1))

set_option maxHeartbeats 2000000 in
theorem signature : Poly Sig.size (fun x => (SigChallengeIDPublicGame.adversary x.p x.q x.J x.n x.A).cost) := by
  have hp : Poly Sig.size (fun x => (ID.paramsWord x.p).length) := linear fun x => by unfold Sig.size;omega
  have hq : Poly Sig.size (fun x => (Signature.paramsWord x.q).length) := linear fun x => by unfold Sig.size;omega
  have hn : Poly Sig.size Sig.n := linear fun x => by unfold Sig.size;omega
  have hk : Poly Sig.size (fun x => (x.J.machine Signature.Alg.keyGen).time) := linear fun x => by unfold Sig.size Signature.cost;omega
  have hl : Poly Sig.size (fun x => (x.J.machine Signature.Alg.sign).time) := linear fun x => by unfold Sig.size Signature.cost;omega
  have hm : Poly Sig.size (fun x => (x.J.machine Signature.Alg.verify).cost) := linear fun x => by unfold Sig.size Signature.cost Machine.cost;omega
  have hmt : Poly Sig.size (fun x => (x.J.machine Signature.Alg.verify).time) := linear fun x => by unfold Sig.size Signature.cost;omega
  have ha : Poly Sig.size (fun x => x.A.cost) := linear fun x => by unfold Sig.size;omega
  have hb : Poly Sig.size (fun x => SigChallengeIDPublicGame.bound x.p x.q x.J x.n) := by
    dsimp only [SigChallengeIDPublicGame.bound,SigChallengeIDActiveCalls.cap];cert
  have hv : Poly Sig.size (fun x => (SigChallengeIDPublicGame.verifier x.p x.q x.J x.n).cost) := by
    have eq (x : Sig) : SigChallengeIDPublicGame.verifier x.p x.q x.J x.n=
        SigChallengeIDGuard.guardedCall true (Signature.paramsWord x.q) x.n (SigChallengeIDPublicGame.bound x.p x.q x.J x.n)
          (x.J.machine Signature.Alg.verify) := by
      rfl
    simp only [eq]
    apply Poly.of_le _ (fun x : Sig => SigChallengeIDGuard.guardedCall_cost true (Signature.paramsWord x.q) x.n
      (SigChallengeIDPublicGame.bound x.p x.q x.J x.n) (x.J.machine Signature.Alg.verify))
    simp only [SigChallengeIDGuard.bound,HashAuthTape.guardedP,SigChallengeIDGuard.preP,parseP,SigChallengeIDGuard.body,
      ite_true,SigChallengeIDGuard.success,SigChallengeID.fields,pcount,pcount_putW,pcount_dropL,pcount_rdL,pcount_frmL,
      List.length_cons,List.length_nil,SigChallengeIDGuard.carryLimit,Carry.onFirstFactor]
    cert
  have hV : Poly Sig.size (fun x => SigChallengeIDPublicGame.viewSize (Signature.paramsWord x.q) (x.J.machine Signature.Alg.keyGen).time) := by
    dsimp only [SigChallengeIDPublicGame.viewSize];cert
  have ht : Poly Sig.size (fun x => (SigChallengeIDPublicGame.host x.p x.q x.J x.n x.A).cost) := by
    apply SigChallengeIDNativeCost.host _ _ _ _ _ _ _ _ hp hn hl _ hV hb ha
    dsimp only [SigChallengeIDPublicGame.viewSize];cert
  apply SigChallengeIDNativeCost.publicVerifier _ _ _ _ _ _ hv hp _ hV hl ht
  simp only [MultiTapeTM.length_frame];cert

end Foundations.SigChallengeIDReductionCost
