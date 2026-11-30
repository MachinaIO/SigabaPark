import Definitions.Def_Foundations_SigmaOrClosedRuns
import Definitions.Def_Foundations_Impl_StreamCipher

/-! Native fixed-challenge views for the two branches of an OR witness. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace Foundations.SigmaOrClosedViews
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigmaProtocol SigmaAndABI SigmaAndClosed
open SigmaOrClosedABI SigmaOrClosedRuns SigmaShares SigmaOrClosedProver
abbrev Word := List Bool
variable {R S : Relation} {p : Params} {A B : Interface} (a : Branch R p A) (b : Branch S p B)
local notation "ORel" => relation R S
local notation "pw" => paramsWord ORel p
local notation "J" => SigmaOrClosedABI.implementation A B pw p.chalLen
include a b

def view (d : Word) (l r : Word × Word) := (pairWord l.1 r.1,encodeTuple [d,l.2,r.2])
def state (d : Word) (l r : Word × Word) := (pairWord l.1 r.1,encodeTuple [d,l.2,r.2])

theorem simulated (y : (R.Y × S.Y)) (c : Word) (hc : IsChal p c) :
    simulate (R:=ORel) p J y c=(uniformWord p.chalLen).bind fun d => SigmaCompose.pair
      (simulate (R:=R) p A.impl y.1 d) (simulate (R:=S) p B.impl y.2 (OTP.xorWord c d)) (view d) := by
  have eq := sim_run A B pw (R.encY y.1) (S.encY y.2) c p.chalLen (a.ylen y.1) (b.ylen y.2) hc _ _ (a.sim y.1) (b.sim y.2) (a.simSize y.1) (b.simSize y.2)
  change ((((simulator A B (paramsWord (relation R S) p).length p.chalLen).M.run (encodeTuple [pw,pairWord (R.encY y.1) (S.encY y.2),c])).map (decodeTuple 2)).map (fun out => (out.getD 0 [],out.getD 1 []))) = _
  rw [eq,PMF.map_comp,PMF.map_bind]
  congr 1;funext d
  rw [SigmaCompose.pair_map]
  exact congrArg (SigmaCompose.pair _ _) (funext fun l => funext fun r => readTwo (view d l r))

omit a b in
theorem requestPair (h y d : Word) : SigmaShares.request (encodeTuple [h,y]) d=encodeTuple [h,y,d] := by
  simp [SigmaShares.request,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

omit a b in
theorem decodeFirst (h : ℕ) (μ ν : Word → PMF (Word × Word)) (D : PMF Word)
    (eq : D=(uniformWord h).bind fun d => SigmaCompose.pair (μ d) (ν d) (SigmaOrHonest.packed d)) :
    D.map rd2=(uniformWord h).bind fun d => SigmaCompose.pair (μ d) (ν d) (state d) := by
  rw [eq,PMF.map_bind]
  apply congrArg (PMF.bind (uniformWord h))
  funext d
  rw [SigmaCompose.pair_map]
  exact congrArg (SigmaCompose.pair _ _) (funext fun l => funext fun r => readTwo (state d l r))

omit a b in
theorem commitRaw (T : Relation) (q : Params) (V : Impl sig) (x : T.X) (y : T.Y) :
    SigmaProtocol.commit (R:=T) q V x y=
      ((V.machine Alg.commit).run (encodeTuple [paramsWord T q,T.encX x,T.encY y])).map rd2 := by
  unfold SigmaProtocol.commit out2 Impl.run
  rw [PMF.map_comp]
  rfl

theorem left_first (x : R.X) (y : (R.Y × S.Y)) :
    SigmaProtocol.commit (R:=ORel) p J (.inl x) y=(uniformWord p.chalLen).bind fun d => SigmaCompose.pair (SigmaProtocol.commit (R:=R) p A.impl x y.1) (simulate (R:=S) p B.impl y.2 d) (state d) := by
  have eq := first_run true A B pw (R.encX x) (R.encY y.1) (S.encY y.2) p.chalLen (a.xlen x) (a.ylen _) (b.ylen _)
    (fun d => (SigmaProtocol.commit (R:=R) p A.impl x y.1)) (fun d => (simulate (R:=S) p B.impl y.2 d)) (fun _ _ => a.first x y.1) (fun d hd => by change (B.impl.machine Alg.simulate).run (SigmaShares.request (encodeTuple [B.header,S.encY y.2]) d)=_;rw [requestPair];exact b.sim y.2 d hd) (fun _ _ => a.firstSize x y.1) (b.simSize y.2)
  rw [commitRaw]
  exact decodeFirst _ _ _ _ eq

theorem left_second (x : R.X) (y : (R.Y × S.Y)) (d l r c : Word) (hd : d.length=p.chalLen)
    (hc : IsChal p c) (hl : l.length=A.state) (hr : r.length=B.response) :
    SigmaProtocol.respond (R:=ORel) p J (.inl x) y (encodeTuple [d,l,r]) c =
      (SigmaProtocol.respond (R:=R) p A.impl x y.1 l (OTP.xorWord c d)).map (fun z => encodeTuple [OTP.xorWord c d,z,r]) := by
  have fresh : IsChal p (OTP.xorWord c d) := by simpa [IsChal] using hc
  have eq := second_run true A B pw (R.encX x) (R.encY y.1) (S.encY y.2) d l r c p.chalLen (a.xlen x) (a.ylen _) (b.ylen _)
    hd hc hl hr _ (a.second _ _ _ _ hl fresh) (a.secondSize _ _ _ _ hl fresh)
  change ((((SigmaOrClosedProver.respond A B (paramsWord (relation R S) p).length p.chalLen).M.run (encodeTuple [pw,wit true (R.encX x),pairWord (R.encY y.1) (S.encY y.2),encodeTuple [d,l,r],c])).map (decodeTuple 1)).map (fun o => o.getD 0 []))=_
  rw [eq,PMF.map_comp,PMF.map_comp]
  apply congrArg (PMF.map · _);funext z;exact readOne _

theorem right_first (x : S.X) (y : (R.Y × S.Y)) :
    SigmaProtocol.commit (R:=ORel) p J (.inr x) y=(uniformWord p.chalLen).bind fun d => SigmaCompose.pair (simulate (R:=R) p A.impl y.1 d) (SigmaProtocol.commit (R:=S) p B.impl x y.2) (state d) := by
  have eq := first_run false A B pw (S.encX x) (R.encY y.1) (S.encY y.2) p.chalLen (b.xlen x) (a.ylen _) (b.ylen _)
    (fun d => (simulate (R:=R) p A.impl y.1 d)) (fun d => (SigmaProtocol.commit (R:=S) p B.impl x y.2)) (fun d hd => by change (A.impl.machine Alg.simulate).run (SigmaShares.request (encodeTuple [A.header,R.encY y.1]) d)=_;rw [requestPair];exact a.sim y.1 d hd) (fun _ _ => b.first x y.2) (a.simSize y.1) (fun _ _ => b.firstSize x y.2)
  rw [commitRaw]
  exact decodeFirst _ _ _ _ eq

theorem right_second (x : S.X) (y : (R.Y × S.Y)) (d l r c : Word) (hd : d.length=p.chalLen)
    (hc : IsChal p c) (hl : l.length=A.response) (hr : r.length=B.state) :
    SigmaProtocol.respond (R:=ORel) p J (.inr x) y (encodeTuple [d,l,r]) c =
      (SigmaProtocol.respond (R:=S) p B.impl x y.2 r (OTP.xorWord c d)).map (fun z => encodeTuple [d,l,z]) := by
  have fresh : IsChal p (OTP.xorWord c d) := by simpa [IsChal] using hc
  have eq := second_run false A B pw (S.encX x) (R.encY y.1) (S.encY y.2) d l r c p.chalLen (b.xlen x) (a.ylen _) (b.ylen _)
    hd hc hl hr _ (b.second _ _ _ _ hr fresh) (b.secondSize _ _ _ _ hr fresh)
  change ((((SigmaOrClosedProver.respond A B (paramsWord (relation R S) p).length p.chalLen).M.run (encodeTuple [pw,wit false (S.encX x),pairWord (R.encY y.1) (S.encY y.2),encodeTuple [d,l,r],c])).map (decodeTuple 1)).map (fun o => o.getD 0 []))=_
  rw [eq,PMF.map_comp,PMF.map_comp]
  apply congrArg (PMF.map · _);funext z;exact readOne _
end Foundations.SigmaOrClosedViews
