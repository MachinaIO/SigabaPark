import Definitions.Def_Foundations_ThresholdBLSTwistGenerator
import Definitions.Def_Foundations_BonehBoyenCertifiedOutput
import Definitions.Def_Foundations_BonehBoyenCollisionAnswer
import Definitions.Def_Foundations_BonehFranklinRealGuess

/-! # The certified twist action in the native signature verifiers and IBE
For generator-subgroup signature points the native boolean tests imply the
scalar verification equations needed for extraction. The same twist law
removes the remaining group-action hypothesis from the stopped DBDH game.
-/
namespace Foundations.BonehBoyen.CertifiedVerifier
open SigabaNeo Cslib Pairing PuncturedPoints CertifiedOutput
open ThresholdBLSTwistCurve (generator raw)
local instance (P : CP) : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩
def T (P : CP) (n : ℕ) := P.val.smul2 n P.val.gen2
theorem raw_t (P : CP) (n : ℕ) : T P n=raw P (n • generator P) := by
  rw [T,←ThresholdBLSTwistCurve.raw_generator P,ThresholdBLSTwistCurve.multiple]

theorem reduce (P : CP) (n : ℕ) : n • generator P=(n%P.val.q) • generator P := by
  have eq : n%P.val.q+(n/P.val.q)*P.val.q=n := by rw [Nat.mul_comm (n/P.val.q),Nat.mod_add_div]
  calc
    n • generator P=(n%P.val.q+(n/P.val.q)*P.val.q) • generator P := congrArg (· • generator P) eq.symm
    _ = _ := by rw [add_nsmul,Nat.mul_comm (n/P.val.q),mul_nsmul,ThresholdBLSTwistCurve.order,nsmul_zero,add_zero]

theorem scale (P : CP) (x y : ℕ) : P.val.smul2 x (T P y)=T P (x*y%P.val.q) := by
  rw [raw_t,ThresholdBLSTwistCurve.multiple,raw_t,smul_smul,reduce P (x*y)]

theorem add (P : CP) (x y : F P) : P.val.add2 (twistPt P x) (twistPt P y)=twistPt P (x+y) := by
  change P.val.add2 (T P x.val) (T P y.val)=T P (x+y).val
  rw [raw_t,raw_t,ThresholdBLSTwistCurve.addition,raw_t,←add_nsmul,ZMod.val_add,reduce]

theorem faithful (P : CP) {x y : F P} (eq : gt P x=gt P y) : x=y := by
  apply ZMod.val_injective
  simpa [Nat.mod_eq_of_lt (ZMod.val_lt x),Nat.mod_eq_of_lt (ZMod.val_lt y)] using
    (Target.powers_eq_iff P.val P.property.1 ..).mp eq

theorem sg (P : CP) (a β m r w : F P)
    (accepted : SG.verify P.val ⟨twistPt P a,gt P β⟩ m.val (r.val,pt P w)=true) :
    w*(a-m)+r=β := by
  have eq := (of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2).2
  have neg : subScalar P.val 0 m.val=(-m).val := by
    have hp := (prime P).out.pos
    have h := CurveModel.cast_sub P.val.q 0 m.val hp
    simp only [Nat.cast_zero,ZMod.natCast_zmod_val,zero_sub] at h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show DLog.ECParams.subm P.val.q 0 m.val<P.val.q from Nat.mod_lt _ hp)] at hh
    exact hh
  change P.val.mul (P.val.pair (pt P w) (P.val.add2 (twistPt P a) (T P (subScalar P.val 0 m.val)))) (gt P r)=gt P β at eq
  rw [neg,show T P (-m).val=twistPt P (-m) from rfl,add,eval_pair,mul_gt] at eq
  simpa [sub_eq_add_neg] using faithful P eq

theorem bb (P : CP) (a b h m r w : F P)
    (accepted : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P h⟩ m.val (r.val,pt P w)=true) :
    w*(a+m+b*r)=h := by
  have eq := (of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2).2
  have mult : P.val.smul2 r.val (twistPt P b)=twistPt P (r*b) := by
    change P.val.smul2 r.val (T P b.val)=T P (r*b).val
    rw [scale,ZMod.val_mul]
  change P.val.pair (pt P w) (P.val.add2 (P.val.add2 (twistPt P a) _) (twistPt P m))=gt P h at eq
  rw [mult,add,add,eval_pair] at eq
  simpa only [mul_comm b r,add_right_comm a] using faithful P eq

theorem extraction (P : CP) (a m r w h : F P) (cs : List (F P)) (d : ℕ)
    (accepted : SG.verify P.val ⟨twistPt P a,gt P (evalPoly a cs)⟩ m.val (r.val,pt P w)=true)
    (fresh : evalPoly m cs≠r) :
    let inv := pt P ((evalPoly m cs-r)⁻¹*(w-quotientEval a m cs))
    combineResult P inv (negativeCorrection P m d inv (pt P (powerTail a m d)))
      (twistPt P (h*a^(d+2))) (twistPt P h)=P.val.gt (h*a^(d+1)).val :=
  CertifiedOutput.dcdh P a m r w h cs d fresh (sg P _ _ _ _ _ accepted)

theorem fresh_tag (P : CP) (hq : 3<P.val.q) (a b m r w blind : F P) (us : List (F P))
    (nz : blind≠0) (fresh : m+b*r∉us)
    (accepted : BB.verify P.val ⟨twistPt P a,twistPt P b,gt P (blind*ExceptionalSchedule.value us a)⟩
      m.val (r.val,pt P w)=true) :
    ((StrongDHAnswer.stage P).M.run (StrongDHAnswer.forgedTape P a (m+b*r) w blind us)).support
      ⊆ SearchWrapper.sdhOK P.val a.val :=
  (StrongDHAnswer.accepted P hq a _ w blind us nz fresh (by simpa only [add_assoc] using bb P _ _ _ _ _ _ accepted)).2

theorem privacy (P : CP) (p : IBE.Params) (C : BonehFranklin.Components) (b : Bool) (A : Machine 3)
    (E : BonehFranklin.StoppedEvent.Summary → Prop) (legal : ∀ t, E t → ∃ i, BonehFranklin.StoppedEvent.selected b t=some i) :
    prob (BonehFranklin.RealGuess.real P p C b A) (fun z => z.2.stopped=false ∧ E (BonehFranklin.StoppedEvent.view z)) =
      prob (BonehFranklin.privacyExp P.val p C b A) (fun t => E (BonehFranklin.StoppedEvent.nativeView t)) / (A.time+1 : ℕ) :=
  BonehFranklin.RealGuess.event P p C b A (fun u v => scale P u.val v.val) E legal
end Foundations.BonehBoyen.CertifiedVerifier
