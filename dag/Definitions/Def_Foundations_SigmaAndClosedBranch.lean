import Definitions.Def_Foundations_SigmaAndClosedPacket

/-! Local fixed-width ABI conditions for the two constituent protocols. Each
condition refers only to one branch and its own executions. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Foundations.SigmaAndClosed
open SigabaNeo Cslib SigmaAndABI SigmaAndClosedPacket SigmaORView SigmaProtocol
abbrev Wd := List Bool

def pairWord (x y : Wd) := encodeTuple [x,y]
def pairEnc {X Y : Type} (f : X ↪ Wd) (g : Y ↪ Wd) : X × Y ↪ Wd where
  toFun z := pairWord (f z.1) (g z.2)
  inj' := by
    intro a b h
    have eq := encodeTuple_injective h
    simp only [List.cons.injEq,and_true] at eq
    exact Prod.ext (f.injective eq.1) (g.injective eq.2)

abbrev conjR (R S : Relation) : Relation where
  X := R.X × S.X
  Y := R.Y × S.Y
  encX := pairEnc R.encX S.encX
  encY := pairEnc R.encY S.encY
  rel x y := R.rel x.1 y.1 ∧ S.rel x.2 y.2
  desc := pairWord R.desc S.desc

noncomputable def raw (A : Interface) (j : Alg) (ws : List Wd) := A.impl.machine j |>.run (encodeTuple (A.header::ws))

structure Branch (R : Relation) (p : Params) (A : Interface) : Prop where
  header : A.header=paramsWord R p
  xlen : ∀ x,(R.encX x).length=A.witness
  ylen : ∀ y,(R.encY y).length=A.statement
  first : ∀ x y,raw A Alg.commit [R.encX x,R.encY y]=(commit (R:=R) p A.impl x y).map report
  firstSize : ∀ x y v,v∈(commit (R:=R) p A.impl x y).support → v.1.length=A.commit ∧ v.2.length=A.state
  second : ∀ x y (s c : Wd),s.length=A.state → IsChal p c →
    raw A Alg.respond [R.encX x,R.encY y,s,c]=(respond (R:=R) p A.impl x y s c).map one
  secondSize : ∀ x y (s c : Wd),s.length=A.state → IsChal p c →
    ∀ z∈(respond (R:=R) p A.impl x y s c).support,z.length=A.response
  decide : ∀ y (t c z : Wd),t.length=A.commit → IsChal p c → z.length=A.response →
    ∃ b,raw A Alg.verify [R.encY y,t,c,z]=PMF.pure (SigmaShares.result b)
  recover : ∀ y (t c z d w : Wd),t.length=A.commit → IsChal p c → z.length=A.response → IsChal p d → w.length=A.response →
    raw A Alg.extract [R.encY y,t,c,z,d,w]=(extract (R:=R) p A.impl y t c z d w).map one
  recoverSize : ∀ y (t c z d w : Wd),t.length=A.commit → IsChal p c → z.length=A.response → IsChal p d → w.length=A.response →
    ∀ x∈(extract (R:=R) p A.impl y t c z d w).support,x.length=A.witness
  sim : ∀ y c,IsChal p c → raw A Alg.simulate [R.encY y,c]=(simulate (R:=R) p A.impl y c).map report
  simSize : ∀ y c,IsChal p c → ∀ z∈(simulate (R:=R) p A.impl y c).support,z.1.length=A.commit ∧ z.2.length=A.response

noncomputable def rd1 (w : Wd) := (decodeTuple 1 w).getD 0 []
noncomputable def rd2 (w : Wd) := ((decodeTuple 2 w).getD 0 [],(decodeTuple 2 w).getD 1 [])
@[simp] theorem readOne (w : Wd) : rd1 (one w)=w := by
  unfold rd1 one;rw [show 1=[w].length by rfl,decodeTuple_encodeTuple];rfl
@[simp] theorem readTwo (v : Wd × Wd) : rd2 (report v)=v := by
  unfold rd2 report;rw [show 2=[v.1,v.2].length by rfl,decodeTuple_encodeTuple];rfl

noncomputable abbrev impl (R S : Relation) (p : Params) (A B : Interface) :=
  checked A B (paramsWord (conjR R S) p) p.chalLen

def pack (u v : Wd × Wd) := (pairWord u.1 v.1,pairWord u.2 v.2)

theorem verdictMass (U : Relation) (q : Params) (V : Impl sig) (y : U.Y) (t c z : Wd) :
    Accepting q V y t c z ↔ (((V.machine Alg.verify).run (encodeTuple [paramsWord U q,U.encY y,t,c,z])).map rd1) [true]=1 := by
  unfold Accepting verify out1 Impl.run
  rw [PMF.map_comp]
  rfl

section
variable {R S : Relation} {p : Params} {A B : Interface} (a : Branch R p A) (b : Branch S p B)
local notation "I" => impl R S p A B
local notation "pw" => paramsWord (conjR R S) p

include a b
theorem first_law (x : R.X × S.X) (y : R.Y × S.Y) :
    commit (R:=conjR R S) p I x y=SigmaCompose.pair (commit (R:=R) p A.impl x.1 y.1) (commit (R:=S) p B.impl x.2 y.2) pack := by
  let cs := [Cell.paired (R.encX x.1) (S.encX x.2),.paired (R.encY y.1) (S.encY y.2)]
  have hs : cs.map Cell.layout=spec A B p.chalLen Alg.commit := by simp [cs,Cell.layout,spec,Alg.commit,a.xlen,b.xlen,a.ylen,b.ylen]
  have h := two A B pw p.chalLen cs Alg.commit (.inl rfl) hs _ _ (a.first ..) (b.first ..) (a.firstSize x.1 y.1) (b.firstSize x.2 y.2)
  change ((((checked A B pw p.chalLen).machine Alg.commit).run (outer cs pw)).map (decodeTuple 2)).map (fun out => (out.getD 0 [],out.getD 1 [])) = _
  rw [canonical _ _ _ _ _ _ hs,h,PMF.map_comp,SigmaCompose.pair_map]
  exact congrArg (SigmaCompose.pair _ _) (funext fun l => funext fun r => readTwo (pack l r))

theorem sim_law (y : R.Y × S.Y) (c : Wd) (hc : IsChal p c) :
    simulate (R:=conjR R S) p I y c=SigmaCompose.pair (simulate (R:=R) p A.impl y.1 c) (simulate (R:=S) p B.impl y.2 c) pack := by
  let cs := [Cell.paired (R.encY y.1) (S.encY y.2),.shared c]
  have hs : cs.map Cell.layout=spec A B p.chalLen Alg.simulate := by simp [cs,Cell.layout,spec,Alg.simulate,a.ylen,b.ylen,show c.length=p.chalLen from hc]
  have h := two A B pw p.chalLen cs Alg.simulate (.inr rfl) hs _ _ (a.sim _ _ hc) (b.sim _ _ hc) (a.simSize _ _ hc) (b.simSize _ _ hc)
  change ((((checked A B pw p.chalLen).machine Alg.simulate).run (outer cs pw)).map (decodeTuple 2)).map (fun out => (out.getD 0 [],out.getD 1 [])) = _
  rw [canonical _ _ _ _ _ _ hs,h,PMF.map_comp,SigmaCompose.pair_map]
  exact congrArg (SigmaCompose.pair _ _) (funext fun l => funext fun r => readTwo (pack l r))

theorem second_law (x : R.X × S.X) (y : R.Y × S.Y) (l r c : Wd) (hl : l.length=A.state) (hr : r.length=B.state) (hc : IsChal p c) :
    respond (R:=conjR R S) p I x y (pairWord l r) c=SigmaCompose.pair (respond (R:=R) p A.impl x.1 y.1 l c) (respond (R:=S) p B.impl x.2 y.2 r c) pairWord := by
  let cs := [Cell.paired (R.encX x.1) (S.encX x.2),.paired (R.encY y.1) (S.encY y.2),.paired l r,.shared c]
  have hs : cs.map Cell.layout=spec A B p.chalLen Alg.respond := by
    simp [cs,Cell.layout,spec,Alg.respond,a.xlen,b.xlen,a.ylen,b.ylen,hl,hr,show c.length=p.chalLen from hc]
  have h := singles A B pw p.chalLen cs Alg.respond (.inl rfl) hs _ _ (a.second _ _ _ _ hl hc) (b.second _ _ _ _ hr hc)
    (a.secondSize _ _ _ _ hl hc) (b.secondSize _ _ _ _ hr hc)
  change ((((checked A B pw p.chalLen).machine Alg.respond).run (outer cs pw)).map (decodeTuple 1)).map (fun out => out.getD 0 []) = _
  rw [canonical _ _ _ _ _ _ hs,h,PMF.map_comp,SigmaCompose.pair_map]
  exact congrArg (SigmaCompose.pair _ _) (funext fun l => funext fun r => readOne (pairWord l r))

theorem recover_law (y : R.Y × S.Y) (t u c z v d z' v' : Wd) (ht : t.length=A.commit) (hu : u.length=B.commit)
    (hc : IsChal p c) (hz : z.length=A.response) (hv : v.length=B.response) (hd : IsChal p d) (hz' : z'.length=A.response) (hv' : v'.length=B.response) :
    extract (R:=conjR R S) p I y (pairWord t u) c (pairWord z v) d (pairWord z' v')=
      SigmaCompose.pair (extract (R:=R) p A.impl y.1 t c z d z') (extract (R:=S) p B.impl y.2 u c v d v') pairWord := by
  let cs := [Cell.paired (R.encY y.1) (S.encY y.2),.paired t u,.shared c,.paired z v,.shared d,.paired z' v']
  have hs : cs.map Cell.layout=spec A B p.chalLen Alg.extract := by
    simp [cs,Cell.layout,spec,Alg.extract,a.ylen,b.ylen,ht,hu,hz,hv,hz',hv',show c.length=p.chalLen from hc,show d.length=p.chalLen from hd]
  have h := singles A B pw p.chalLen cs Alg.extract (.inr rfl) hs _ _ (a.recover _ _ _ _ _ _ ht hc hz hd hz')
    (b.recover _ _ _ _ _ _ hu hc hv hd hv') (a.recoverSize _ _ _ _ _ _ ht hc hz hd hz') (b.recoverSize _ _ _ _ _ _ hu hc hv hd hv')
  change ((((checked A B pw p.chalLen).machine Alg.extract).run (outer cs pw)).map (decodeTuple 1)).map (fun out => out.getD 0 []) = _
  rw [canonical _ _ _ _ _ _ hs,h,PMF.map_comp,SigmaCompose.pair_map]
  exact congrArg (SigmaCompose.pair _ _) (funext fun l => funext fun r => readOne (pairWord l r))

omit a b in
theorem acc_raw {U : Relation} {V : Interface} (v : Branch U p V) (y : U.Y) (t c z : Wd) (bit : Bool)
    (eq : raw V Alg.verify [U.encY y,t,c,z]=PMF.pure (SigmaShares.result bit)) :
    Accepting (R:=U) p V.impl y t c z ↔ bit=true := by
  change (((((V.impl.machine Alg.verify).run (encodeTuple (paramsWord U p::[U.encY y,t,c,z]))).map (decodeTuple 1)).map (fun o => o.getD 0 [])) [true]=1) ↔ _
  rw [←v.header,show (V.impl.machine Alg.verify).run _=_ from eq,PMF.pure_map,PMF.pure_map]
  change PMF.pure (rd1 (one [bit])) [true]=1 ↔ _
  cases bit <;> simp

theorem accepts (y : R.Y × S.Y) (t u c z v : Wd) (ht : t.length=A.commit) (hu : u.length=B.commit)
    (hc : IsChal p c) (hz : z.length=A.response) (hv : v.length=B.response) :
    Accepting (R:=conjR R S) p I y (pairWord t u) c (pairWord z v) ↔ Accepting (R:=R) p A.impl y.1 t c z ∧ Accepting (R:=S) p B.impl y.2 u c v := by
  let cs := [Cell.paired (R.encY y.1) (S.encY y.2),.paired t u,.shared c,.paired z v]
  have hs : cs.map Cell.layout=spec A B p.chalLen Alg.verify := by
    simp [cs,Cell.layout,spec,Alg.verify,a.ylen,b.ylen,ht,hu,hz,hv,show c.length=p.chalLen from hc]
  obtain ⟨i,hi⟩ := a.decide y.1 t c z ht hc hz
  obtain ⟨j,hj⟩ := b.decide y.2 u c v hu hc hv
  apply Iff.trans _ (and_congr (acc_raw a _ _ _ _ _ hi).symm (acc_raw b _ _ _ _ _ hj).symm)
  have eq := decision A B pw p.chalLen cs hs i j hi hj
  rw [verdictMass (conjR R S) p I y (pairWord t u) c (pairWord z v)]
  have qeq := (canonical A B pw p.chalLen cs Alg.verify hs).trans eq
  change (((I).machine Alg.verify).run (encodeTuple [pw,(conjR R S).encY y,pairWord t u,c,pairWord z v]))=_ at qeq
  rw [qeq,PMF.pure_map]
  change PMF.pure (rd1 (one [i && j])) [true]=1 ↔ _
  cases i <;> cases j <;> simp

end
end Foundations.SigmaAndClosed
