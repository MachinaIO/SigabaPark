import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier
import Definitions.Def_Foundations_BonehBoyenUnusedSlots

/-! A second-orientation forgery with nonzero nonce can be normalized
without computing the logarithm of its signature point. Equal tags yield
the other secret coefficient from the signed and forged public scalars. -/
namespace Foundations.BonehBoyen.ExceptionalForgery
open SigabaNeo Cslib PuncturedPoints
open CertifiedOutput (gt twistPt)
theorem collision (P : CP) (hq : 3<P.val.q) (a b h m r w n t v : F P)
    (nh : h≠0) (hr : r≠0) (ht : t≠0)
    (first : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P h⟩ m.val (r.val,pt P w)=true)
    (second : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P h⟩ n.val (t.val,pt P v)=true)
    (fresh : (m,r,w)≠(n,t,v)) (hit : (m+a)/r=(n+a)/t) :
    ((CollisionAnswer.stage P true).M.run (encodeTuple (CurveField.fields P.val.q [m.val,r.val,n.val,t.val]))).support
      ⊆ SearchWrapper.sdhOK P.val a.val := by
  have ne := UnusedSlots.distinct_pair a b h m r w n t v nh
    (CertifiedVerifier.bb P _ _ _ _ _ _ first) (CertifiedVerifier.bb P _ _ _ _ _ _ second) fresh
  exact (CollisionAnswer.accepted P hq true a m r n t ne ⟨hr,ht,hit⟩).2

theorem fresh (P : CP) (hq : 3<P.val.q) (a b m r w blind : F P) (us : List (F P))
    (hr : r≠0) (nz : blind≠0) (outside : (m+a)/r∉us)
    (accepted : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P (blind*ExceptionalSchedule.value us b)⟩
      m.val (r.val,pt P w)=true) :
    ((StrongDHAnswer.stage P).M.run (StrongDHAnswer.forgedTape P b ((m+a)/r) (r*w) blind us)).support
      ⊆ SearchWrapper.sdhOK P.val b.val := by
  apply (StrongDHAnswer.accepted P hq b _ _ blind us nz outside _).2
  have hv := CertifiedVerifier.bb P _ _ _ _ _ _ accepted
  calc
    r*w*(b+(m+a)/r)=w*(a+m+b*r) := by field_simp;ring
    _ = _ := hv

/-- At a zero transformed nonce the public forged message can itself
identify the secret whenever the shifted message vanishes. -/
theorem disclosed (P : CP) (hq : 3<P.val.q) (a m : F P) (reveal : m+a=0) :
    ((CollisionAnswer.stage P false).M.run (encodeTuple (CurveField.fields P.val.q [m.val,1,0,0]))).support
      ⊆ SearchWrapper.sdhOK P.val a.val := by
  have one : (1:F P).val=1 := ZMod.val_one'' (by omega)
  have zero : (0:F P).val=0 := ZMod.val_zero
  have h := CollisionAnswer.accepted P hq false a m 1 0 0 (by simp) (by simpa using reveal)
  simpa only [one,zero] using h.2

end Foundations.BonehBoyen.ExceptionalForgery
