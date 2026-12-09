import Definitions.Def_Foundations_SigmaOrClosedRuns
import Definitions.Def_Foundations_SigmaAndClosedSecurity

/-! Special soundness for the native OR verifier and extractor on arbitrary
commitments and responses. A change of the disclosed share selects the left
extractor, and an unchanged share selects the right extractor. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Foundations.SigmaOrClosedSound
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaAndClosedPacket
open SigmaOrClosedABI SigmaShares GQTape RSAHashWires RSAHashStages ShamirRoot
abbrev Wd := List Bool
variable {R S : Relation} {p : Params} {A B : Interface}
local notation "ORel" => relation R S
local notation "pw" => paramsWord ORel p
local notation "J" => SigmaOrClosedABI.implementation A B pw p.chalLen

theorem decodePair (a b : ℕ) (w : Wd) (h : LamportCanonU.FitsWord (pat (.paired a b)) w) :
    ∃ l r,w=pairWord l r ∧ l.length=a ∧ r.length=b := by
  obtain ⟨c,eq,enc⟩ := (cell ..).mp h
  cases c with
  | shared => cases eq
  | paired l r => exact ⟨l,r,enc.symm,(Field.paired.inj eq).1,(Field.paired.inj eq).2⟩

theorem decompose (y : (R.Y × S.Y)) (t c z : Wd) (ok : Accepting (R:=ORel) p J y t c z) :
    ∃ l r d u v : Wd,t=pairWord l r ∧ z=encodeTuple [d,u,v] ∧ l.length=A.commit ∧ r.length=B.commit ∧
      d.length=p.chalLen ∧ u.length=A.response ∧ v.length=B.response := by
  let ws := [pw,(relation R S).encY y,t,c,z]
  have fit : LamportCanonU.FitsWord (SigmaOrClosedPublic.schema A B pw p.chalLen) (encodeTuple ws) := by
    by_contra nf
    have bad := SigmaOrClosedPublic.reject A B pw p.chalLen (encodeTuple ws) nf
    exact rejected (U := relation R S) p J y t c z bad ok
  have facts := (layouts _ _).mp fit
  change List.Forall₂ LamportCanonU.FitsWord _ [pw,(relation R S).encY y,t,c,z] at facts
  cases facts with
  | cons _ f => cases f with
    | cons _ f => cases f with
      | cons ft f => cases f with
        | cons _ f => cases f with
          | cons fz _ =>
            obtain ⟨l,r,et,hl,hr⟩ := decodePair _ _ _ ft
            obtain ⟨ws,ez,a⟩ := (SigmaPacket.layout_iff ..).mp fz
            cases a with
            | cons hd a => cases a with
              | cons hu a => cases a with
                | cons hv a =>
                  cases a
                  exact ⟨l,r,_,_,_,et,ez,hl,hr,(LamportCanonU.wild ..).mp hd,
                    (LamportCanonU.wild ..).mp hu,(LamportCanonU.wild ..).mp hv⟩

variable (a : Branch R p A) (b : Branch S p B)
include a b
theorem accepts (y : (R.Y × S.Y)) (l r c d u v : Wd) (hl : l.length=A.commit) (hr : r.length=B.commit) (hc : IsChal p c)
    (hd : d.length=p.chalLen) (hu : u.length=A.response) (hv : v.length=B.response) :
    Accepting (R:=ORel) p J y (pairWord l r) c (encodeTuple [d,u,v]) ↔
    Accepting (R:=R) p A.impl y.1 l d u ∧ Accepting (R:=S) p B.impl y.2 r (OTP.xorWord c d) v := by
  obtain ⟨i,hi⟩ := a.decide y.1 l d u hl hd hu
  obtain ⟨j,hj⟩ := b.decide y.2 r (OTP.xorWord c d) v hr (by simpa [IsChal] using hc) hv
  refine Iff.trans ?_ (and_congr (acc_raw a y.1 l d u i hi).symm (acc_raw b y.2 r (OTP.xorWord c d) v j hj).symm)
  rw [verdictMass ORel p J y (pairWord l r) c (encodeTuple [d,u,v])]
  have e := SigmaOrClosedPublic.run A B pw (R.encY y.1) (S.encY y.2) l r c d u v p.chalLen (a.ylen _) (b.ylen _) hl hr hc hd hu hv i j hi hj
  change ((J).machine Alg.verify).run (encodeTuple [pw,(relation R S).encY y,pairWord l r,c,encodeTuple [d,u,v]])=_ at e
  rw [e,PMF.pure_map]
  change PMF.pure (rd1 (one [i && j])) [true]=1 ↔ _
  cases i <;> cases j <;> simp

theorem recover (y : (R.Y × S.Y)) (l r c d u v c' d' u' v' : Wd)
    (hl : l.length=A.commit) (hr : r.length=B.commit) (hc : c.length=p.chalLen) (hd : d.length=p.chalLen)
    (hu : u.length=A.response) (hv : v.length=B.response) (hc' : c'.length=p.chalLen) (hd' : d'.length=p.chalLen)
    (hu' : u'.length=A.response) (hv' : v'.length=B.response) :
    extract (R:=ORel) p J y (pairWord l r) c (encodeTuple [d,u,v]) c' (encodeTuple [d',u',v']) =
      if d=d' then (extract (R:=S) p B.impl y.2 r (OTP.xorWord c d) v (OTP.xorWord c' d') v').map (false::·)
      else (extract (R:=R) p A.impl y.1 l d u d' u').map (true::·) := by
  let ws := [pw,(relation R S).encY y,pairWord l r,c,encodeTuple [d,u,v],c',encodeTuple [d',u',v']]
  have len : ws.map List.length=eSizes A B (paramsWord (relation R S) p).length p.chalLen := by
    change ([pw,pairWord (R.encY y.1) (S.encY y.2),pairWord l r,c,encodeTuple [d,u,v],c',encodeTuple [d',u',v']].map List.length)=_
    simp [eSizes,SigmaOrClosedPublic.sizes,SigmaOrClosedProver.frame3,limbs2,pairWord,encodeTuple_cons,encodeTuple_nil,
      a.ylen,b.ylen,hl,hr,hc,hd,hu,hv,hc',hd',hu',hv'];omega
  have yl := firstField_eval ws 1 (R.encY y.1) (S.encY y.2) rfl
  have yr := secondField_eval ws 1 (R.encY y.1) (S.encY y.2) rfl
  have tl := firstField_eval ws 2 l r rfl
  have tr := secondField_eval ws 2 l r rfl
  have z := SigmaOrClosedPublic.parts_run ws 4 d u v rfl
  have zz := SigmaOrClosedPublic.parts_run ws 6 d' u' v' rfl
  rw [a.ylen] at yl;rw [a.ylen,b.ylen] at yr;rw [hl] at tl;rw [hl,hr] at tr
  rw [hd,hu,hv] at z;rw [hd',hu',hv'] at zz
  let L := SigmaOrClosedExtract.pre A (R.encY y.1) l u u'
  let H := SigmaOrClosedExtract.pre B (S.encY y.2) r v v'
  have pre := route_run _ (eInputs A B p.chalLen) ws len
  have into : (route (eSizes A B (paramsWord (relation R S) p).length p.chalLen) (eInputs A B p.chalLen)).M.run (encodeTuple ws)=PMF.pure (encodeTuple [L,H,c,d,c',d']) := by
    simpa only [L,H,SigmaOrClosedExtract.pre,eInputs,eval_tuple,List.map_cons,List.map_nil,yl,yr,tl,tr,z.1,z.2.1,z.2.2,
      zz.1,zz.2.1,zz.2.2,eval,List.map_id_fun,id_eq,show ws[3]?.getD []=c from rfl,show ws[5]?.getD []=c' from rfl] using pre
  have x1 : IsChal p (OTP.xorWord c d) := by simpa [IsChal] using hc
  have x2 : IsChal p (OTP.xorWord c' d') := by simpa [IsChal] using hc'
  have fin := SigmaOrClosedExtract.law A B p.chalLen (R.encY y.1) (S.encY y.2) l r u v u' v' c d c' d' (a.ylen _) (b.ylen _) hl hr hu hv hu' hv' hc hd hc' hd' _ _
    (a.recover y.1 l d u d' u' hl hd hu hd' hu') (b.recover y.2 r (OTP.xorWord c d) v (OTP.xorWord c' d') v' hr x1 hv x2 hv') (a.recoverSize y.1 l d u d' u' hl hd hu hd' hu')
    (b.recoverSize y.2 r (OTP.xorWord c d) v (OTP.xorWord c' d') v' hr x1 hv x2 hv')
  change ((((extractor A B (paramsWord (relation R S) p).length p.chalLen).M.run (encodeTuple ws)).map (decodeTuple 1)).map (fun out => out.getD 0 []))=_
  rw [extractor,followed _ _ _ _ into,fin,PMF.map_comp]
  by_cases eq : d=d' <;> simp only [eq,ite_true,ite_false,PMF.map_comp,Function.comp_def] <;> apply congrArg (PMF.map · _) <;> funext x <;> exact readOne _

theorem sound (sA : SpecialSound R p A.impl) (sB : SpecialSound S p B.impl) : SpecialSound ORel p J := by
  intro y t c z c' z' hc hc' neq yes yes' out hout
  obtain ⟨l,r,d,u,v,rfl,rfl,hl,hr,hd,hu,hv⟩ := decompose y t c z yes
  obtain ⟨l',r',d',u',v',et,rfl,_,_,hd',hu',hv'⟩ := decompose y _ c' z' yes'
  have e := encodeTuple_injective et
  simp only [List.cons.injEq,and_true] at e
  obtain ⟨rfl,rfl⟩ := e
  have z := (accepts a b _ _ _ _ _ _ _ hl hr hc hd hu hv).mp yes
  have w := (accepts a b _ _ _ _ _ _ _ hl hr hc' hd' hu' hv').mp yes'
  rw [recover a b _ _ _ _ _ _ _ _ _ _ _ hl hr hc hd hu hv hc' hd' hu' hv'] at hout
  split at hout
  next eq =>
    subst d'
    have diff := SigmaOrFork.separated c d c' d neq
    simp only [ite_true] at diff
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨v,hv,rfl⟩ := hout
    obtain ⟨x,enc,rel⟩ := sB _ _ _ _ _ _ (by simpa [IsChal] using hc) (by simpa [IsChal] using hc') diff z.2 w.2 v hv
    exact ⟨.inr x,congrArg (false::·) enc,rel⟩
  next diff =>
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨v,hv,rfl⟩ := hout
    obtain ⟨x,enc,rel⟩ := sA _ _ _ _ _ _ hd hd' diff z.1 w.1 v hv
    exact ⟨.inl x,congrArg (true::·) enc,rel⟩
end Foundations.SigmaOrClosedSound
