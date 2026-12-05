import Definitions.Def_Foundations_BonehBoyenSecondSearch
import Definitions.Def_Foundations_BonehBoyenRandomSigner

/-! Theorem 15.4, both collision orientations. The terminal tape receives
the native forgery and one signed journal entry. It reads the two messages
and the nonce fields of their nested signatures and solves the original
q-SDH search problem without the exponent of either signature point. -/
namespace Foundations.BonehBoyen.JournalCollision
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing PuncturedPoints
open RSAHashWires RSAHashStages ShamirRoot
open CertifiedOutput (twistPt gt)

def width (P : CP) := Sampler.width P.val.q
def sigSize (P : CP) := bytes [width P,CurvePoint.size P.val.curve]
def pairSize (P : CP) (l : ℕ) := bytes [l,sigSize P]
def record (P : CP) (l : ℕ) (m r w : F P) :=
  encodeTuple [toBits l m.val,SignMachine.signature P.val r.val (pt P w)]
def numbers (P : CP) (l : ℕ) (i : ℕ) : List Expr :=
  [RandomSigner.padded l (CurveField.W P.val.q) (.payload l (.reg i)),
   RandomSigner.padded (width P) (CurveField.W P.val.q)
     (.payload (width P) (.payload (sigSize P) (.drop (2*l+1) (.reg i))))]
noncomputable def decode (P : CP) (l : ℕ) := route [pairSize P l,pairSize P l]
  (tuple (numbers P l 0 ++ numbers P l 1))
noncomputable def stage (P : CP) (l : ℕ) (op : Bool) :=
  seq (decode P l) (CollisionAnswer.stage P op)

private theorem fields (P : CP) (l : ℕ) (m r w : F P) :
    (record P l m r w).length=pairSize P l ∧
    payload false l (record P l m r w)=toBits l m.val ∧
    payload false (width P) (payload false (sigSize P) ((record P l m r w).drop (2*l+1)))=
      toBits (width P) r.val := by
  let u := toBits l m.val
  let n := P.val.curve.desc.encScalar r.val
  let v := P.val.curve.encPoint (pt P w)
  let s := encodeTuple [n,v]
  have nh : n=toBits (width P) r.val := DHM.bitsLE_eq_toBits ..
  have ul : u.length=l := length_toBits ..
  have nl : n.length=width P := by rw [nh,length_toBits]
  have vl : v.length=CurvePoint.size P.val.curve := CurvePoint.point_len ..
  have sl : s.length=sigSize P := by simp [s,sigSize,enc_len,nl,vl]
  change (encodeTuple [u,s]).length=_ ∧ payload false l (encodeTuple [u,s])=_ ∧
    payload false (width P) (payload false _ ((encodeTuple [u,s]).drop (2*l+1)))=_
  refine ⟨by simp [enc_len,pairSize,ul,sl],?_,?_⟩
  · rw [←ul,encodeTuple_cons,payload_frame,ul]
  · rw [←ul,encodeTuple_cons,←length_frame,List.drop_left,encodeTuple_cons,←sl,payload_frame]
    rw [←nl];change payload false n.length (encodeTuple [n,v])=_
    rw [encodeTuple_cons,payload_frame,nh,length_toBits]

theorem decode_run (P : CP) (l : ℕ) (hl : l≤CurveField.W P.val.q) (m r w n t v : F P)
    (hm : m.val<2^l) (hn : n.val<2^l) :
    (decode P l).M.run (encodeTuple [record P l m r w,record P l n t v]) =
      PMF.pure (encodeTuple (CurveField.fields P.val.q [m.val,r.val,n.val,t.val])) := by
  have f := fields P l m r w
  have g := fields P l n t v
  have hw : width P≤CurveField.W P.val.q := by
    have := Nat.lt_size.mpr (Nat.log2_self_le (n:=P.val.q) (NeZero.ne _))
    change P.val.q.log2+1≤P.val.q.size+1;omega
  have cap (z : F P) : z.val<2^width P := z.val_lt.trans Nat.lt_log2_self
  rw [decode,route_run _ _ _ (by simp [f.1,g.1])]
  simp [numbers,eval_tuple,eval,RandomSigner.padded,f.2.1,g.2.1,f.2.2,g.2.2,
    RandomSigner.pad _ _ _ hl hm,RandomSigner.pad _ _ _ hl hn,RandomSigner.pad _ _ _ hw (cap r),
    RandomSigner.pad _ _ _ hw (cap t),CurveField.fields,AdditivePad.word]

def good (P : CP) (l : ℕ) (op : Bool) (x : ℕ) : Set Word := {z |
  ∃ a b h m r w n t v : F P, (if op then a else b).val=x ∧ h≠0 ∧
    m.val<2^l ∧ n.val<2^l ∧ (m,r,w)≠(n,t,v) ∧
    BB.verify P.val ⟨twistPt P a,twistPt P b,gt P h⟩ m.val (r.val,pt P w)=true ∧
    BB.verify P.val ⟨twistPt P a,twistPt P b,gt P h⟩ n.val (t.val,pt P v)=true ∧
    (if op then r≠0 ∧ t≠0 ∧ (m+a)/r=(n+a)/t else m+b*r=n+b*t) ∧
    z=encodeTuple [record P l m r w,record P l n t v]}
noncomputable def game (P : CP) (l d : ℕ) (op : Bool) :=
  (scalar P.val).map fun x => (encodeTuple (SearchWrapper.fields P.val d x 0 true),good P l op x)
noncomputable def solver (P : CP) (l d : ℕ) (op : Bool) (A : Machine) :=
  SearchWrapper.wrapper (SearchWrapper.lengths P.val d true) (A.andThenLin (stage P l op).M)
noncomputable def factor (P : CP) (l d : ℕ) (op : Bool) :=
  SearchWrapper.factor (SearchWrapper.lengths P.val d true)*(500000*(stage P l op).bound)

theorem gain (P : CP) (l d : ℕ) (op : Bool) (hq : 3<P.val.q) (hl : l≤CurveField.W P.val.q)
    (ds : List ℕ) (A : Machine) :
    A.solveProb (game P l d op) ≤ (qSDH.problem ⟨P.val,d,ds⟩).gain (solver P l d op A) := by
  apply LE.le.trans_eq _ (SearchWrapper.qGain P.val d ds (A.andThenLin (stage P l op).M)).symm
  apply SecondSearch.process
  rintro x raw ⟨a,b,h,m,r,w,n,t,v,hx,nh,hm,hn,fr,h₁,h₂,col,rfl⟩
  rw [stage,followed _ _ _ _ (decode_run P l hl m r w n t v hm hn),←hx]
  cases op with
  | true => exact ExceptionalForgery.collision P hq a b h m r w n t v nh col.1 col.2.1 h₁ h₂ fr col.2.2
  | false =>
    exact UnusedSlots.signed_collision P hq a b h m r w n t v nh (CertifiedVerifier.bb P _ _ _ _ _ _ h₁)
      (CertifiedVerifier.bb P _ _ _ _ _ _ h₂) fr col

theorem cost (P : CP) (l d : ℕ) (op : Bool) (A : Machine) :
    (solver P l d op A).cost≤factor P l d op*A.cost := by
  have h := (Machine.cost_andThenLin_le_mul A (stage P l op).M).trans (Nat.mul_le_mul_left _ (stage P l op).cost)
  exact ((SearchWrapper.cost _ _).trans (Nat.mul_le_mul_left _ h)).trans_eq (by unfold factor;ring)

theorem bits (P : CP) (l d H s : ℕ) (op : Bool) (hq : 3<P.val.q) (hl : l≤CurveField.W P.val.q)
    (ds : List ℕ) (hard : qSDH.HardAt ⟨P.val,d,ds⟩ H) (A : Machine) (budget : 2^s*factor P l d op≤2^H) :
    WinBits s A.cost (A.solveProb (game P l d op)) := by
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simpa using gain P l d op hq hl ds A) (cost P l d op A) (hard (solver P l d op A))
  simp only [one_mul,mul_zero,add_zero];exact_mod_cast budget
end Foundations.BonehBoyen.JournalCollision
