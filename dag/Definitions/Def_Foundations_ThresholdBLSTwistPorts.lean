import Definitions.Def_Foundations_ThresholdBLSQuadraticCode

/-! Fixed-width tape conversion between public twist points and quadratic arithmetic registers. -/
namespace Foundations.ThresholdBLSTwistPorts
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing Cslib Pairing
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSQuadraticCode
variable (P : Certified.Params)
def pointSize := 4*P.val.curve.width+1
theorem point_len (u : TwistPoint) : (P.val.encTwist u).length=pointSize P := by
  cases u with
  | none => simp [Params.encTwist,pointSize]
  | some u => obtain ⟨x,y⟩ := u;simp [Params.encTwist,Params.enc2,DHM.bitsLE_eq_toBits,pointSize];omega

def field (e : Expr) := Expr.cat (.take P.val.curve.width e)
  (.literal (List.replicate (CurveField.W P.val.p-P.val.curve.width) false))
def next (e : Expr) := Expr.drop P.val.curve.width e
def coord (e : Expr) := tuple [field P e,field P (next P e)]
def strip (i : ℕ) := Expr.drop 1 (.reg i)
def point (i : ℕ) := [coord P (strip i),coord P (next P (next P (strip i)))]
noncomputable def unpack := route [pointSize P,pointSize P] (tuple (point P 0++point P 1))

private theorem take (x : ℕ) (r : List Bool) :
    (DLog.bitsLE P.val.curve.width x++r).take P.val.curve.width=DLog.bitsLE P.val.curve.width x := by
  simpa [DHM.bitsLE_eq_toBits] using List.take_append_length (l₁:=DLog.bitsLE P.val.curve.width x) (l₂:=r)
private theorem drop (x : ℕ) (r : List Bool) :
    (DLog.bitsLE P.val.curve.width x++r).drop P.val.curve.width=r := by
  simpa [DHM.bitsLE_eq_toBits] using List.drop_append_length (l₁:=DLog.bitsLE P.val.curve.width x) (l₂:=r)

theorem unpack_run (x y z t : F2) (hx : BLSKeyEncoding.good P x) (hy : BLSKeyEncoding.good P y)
    (hz : BLSKeyEncoding.good P z) (ht : BLSKeyEncoding.good P t) :
    (unpack P).M.run (encodeTuple [P.val.encTwist (some (x,y)),P.val.encTwist (some (z,t))])=
      PMF.pure (encodeTuple ([x,y,z,t].map (wire P))) := by
  rw [unpack,route_run _ _ _ (by simp [point_len])]
  have pad (v : ℕ) (h : v<P.val.p) := CurvePoint.pad_word P.val.curve v h
  have last (v : ℕ) : (DLog.bitsLE P.val.curve.width v).take P.val.curve.width=DLog.bitsLE P.val.curve.width v := by
    simpa using take P v []
  simp [point,strip,coord,field,next,Params.encTwist,Params.enc2,eval_tuple,eval,List.append_assoc,
    take,drop,last,pad _ hx.1,pad _ hx.2,pad _ hy.1,pad _ hy.2,pad _ hz.1,pad _ hz.2,pad _ ht.1,pad _ ht.2,
    wire,CurveField.fields,Params.p]

def packExpr := Expr.cat (.literal [true])
  (.cat (.take P.val.curve.width (.reg 0)) (.cat (.take P.val.curve.width (.reg 1))
    (.cat (.take P.val.curve.width (.reg 2)) (.take P.val.curve.width (.reg 3)))))
noncomputable def pack := route (CurveField.sizes P.val.p 4) (packExpr P)

theorem pack_run (x y : F2) : (pack P).M.run (wire P x++wire P y)=PMF.pure (P.val.encTwist (some (x,y))) := by
  have eqn : wire P x++wire P y=encodeTuple (CurveField.fields P.val.p [x.1,x.2,y.1,y.2]) := by
    simp [wire,CurveField.fields,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eqn,pack,route_run (CurveField.sizes P.val.p 4) _ _ (CurveField.lens P.val.p [x.1,x.2,y.1,y.2])]
  have w := CurveAffine.width_le P.val.curve (Params.primes_of_check P.property.1).1.pos
  have ht (n : ℕ) : (toBits (AdditivePad.width P.val.p) n).take P.val.curve.width=toBits P.val.curve.width n := ModArith.take_toBits _ _ _ w
  simp [packExpr,eval,CurveField.fields,Params.encTwist,Params.enc2,DHM.bitsLE_eq_toBits,AdditivePad.word,
    ht,List.append_assoc]

end Foundations.ThresholdBLSTwistPorts
