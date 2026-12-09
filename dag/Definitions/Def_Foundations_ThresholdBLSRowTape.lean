import Definitions.Def_Foundations_ThresholdBLSTwistScalar
import Definitions.Def_Foundations_ThresholdBLSWeightedTape

/-! One clocked row computes two scalar multiples from runtime coefficients and encoded group elements. -/
namespace Foundations.ThresholdBLSRowTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSLinear
def slots (k w : ℕ) := [k,w,k,w]
def first (zero : W) := tuple [.reg 0,.reg 1,.literal zero]
def second := tuple [.reg 3,.reg 4,.reg 0]
noncomputable def machine (k w : ℕ) (zero : W) (S : Stage) := ShamirRoot.seq
  (save (slots k w) (first zero) S) (ShamirRoot.seq (route (w::slots k w) second) S)

theorem run (k w : ℕ) (zero : W) (S : Stage) (c x b y acc out : W)
    (hc : c.length=k) (hx : x.length=w) (hb : b.length=k) (hy : y.length=w) (ha : acc.length=w)
    (one : S.M.run (encodeTuple [c,x,zero])=PMF.pure acc)
    (two : S.M.run (encodeTuple [b,y,acc])=PMF.pure out) :
    (machine k w zero S).M.run (encodeTuple [c,x,b,y])=PMF.pure out := by
  let ws := [c,x,b,y]
  have l : ws.map List.length=slots k w := by simp [ws,slots,hc,hx,hb,hy]
  have add := save_run (slots k w) (first zero) S ws acc l (by simpa [ws,first,eval_tuple,eval] using one)
  have route' := route_run (w::slots k w) second (acc::ws) (by simp [ha,l])
  exact (followed _ _ _ _ add).trans ((followed _ _ _ _ route').trans (by simpa [ws,second,eval_tuple,eval] using two))

variable (P : Certified.Params)
def k := P.val.q.log2+1
def bits (c : F P) := toBits (k P) c.val
def g1Width := CurvePoint.size P.val.curve
noncomputable def g1 := machine (k P) (g1Width P) (encode P 0) (CurveScalar.machine P.val.curve P.val.q.log2)

theorem g1_len (x : F P) : (encode P x).length=g1Width P := CurvePoint.point_len ..
theorem g1_step (c x y : F P) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run (encodeTuple [bits P c,encode P x,encode P y])=
      PMF.pure (encode P (y+c*x)) := by
  have read (v : F P) : BLSExtraction.readPoint P (encode P v)=BLSArithmetic.point P v.val :=
    BLSExtraction.read_encoded P _ (BLSArithmetic.point_reduced P _)
  have enc (v : F P) : P.val.curve.encPoint (BLSArithmetic.point P v.val)=encode P v := rfl
  simpa only [ThresholdBLSWeightedTape.registers,read,CurveRound.registers,enc,bits,k] using ThresholdBLSWeightedTape.step P c x y

theorem g1_run (c b x y : F P) :
    (g1 P).M.run (encodeTuple [bits P c,encode P x,bits P b,encode P y])=PMF.pure (encode P (c*x+b*y)) := by
  exact run _ _ _ _ _ _ _ _ (encode P (c*x)) _ (length_toBits ..) (g1_len P x) (length_toBits ..) (g1_len P y) (g1_len P (c*x))
    (by simpa using g1_step P c x 0) (g1_step P b y (c*x))

local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩
open ThresholdBLSTwistCurve ThresholdBLSTwistPorts in
noncomputable def g2 := machine (k P) (pointSize P) (P.val.encTwist none) (ThresholdBLSTwistScalar.machine P P.val.q.log2)

open ThresholdBLSTwistCurve ThresholdBLSTwistPorts in
theorem g2_run (c b : F P) (x y : Pt P) :
    (g2 P).M.run (encodeTuple [bits P c,P.val.encTwist (raw P x),bits P b,P.val.encTwist (raw P y)])=
      PMF.pure (P.val.encTwist (raw P (c.val • x+b.val • y))) := by
  refine run _ _ _ _ _ _ _ _ (P.val.encTwist (raw P (c.val • x))) _ (length_toBits ..) (point_len ..) (length_toBits ..) (point_len ..) (point_len ..) ?_ ?_
  · simpa [ThresholdBLSTwistRound.registers,bits,k,raw] using
      ThresholdBLSTwistScalar.run P P.val.q.log2 c.val x 0 ((ZMod.val_lt c).trans Nat.lt_log2_self)
  · exact ThresholdBLSTwistScalar.run P P.val.q.log2 b.val y (c.val • x) ((ZMod.val_lt b).trans Nat.lt_log2_self)

end Foundations.ThresholdBLSRowTape
