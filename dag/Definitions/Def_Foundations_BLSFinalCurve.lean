import Definitions.Def_Foundations_BLSSourceReply
import Definitions.Def_Foundations_BLSReferenceBound

/-! # Terminal BLS extraction from the raw forged signature and stored mask
The scalar subtraction and the curve evaluation are both closed tape
machines. The guarantee covers every marked signature accepted by the game. -/
namespace Foundations.BLSFinalCurve
open SigabaNeo SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSArithmetic
open ShamirRoot RSAHashStages RSAHashWires

def W (P : Certified.Params) := P.val.q.log2+1
def slots (P : Certified.Params) := [W P,CurvePoint.size P.val.curve,CurvePoint.size P.val.curve]
def input (P : Certified.Params) (r : Scalar P) (u sig : Word) := encodeTuple [toBits (W P) r.val,u,sig]
def subtractArg (P : Certified.Params) := Expr.cat (.literal (toBits (W P) P.val.q)) (.reg 0)
noncomputable def stage (P : Certified.Params) :=
  seq (save (slots P) (subtractArg P) (RSAHashUnitBranch.diff false (W P)))
    (seq (route (W P::slots P) (tuple [.reg 0,.reg 2,.reg 3])) (CurveScalar.machine P.val.curve P.val.q.log2))

theorem arithmetic (P : Certified.Params) (r : Scalar P) (u sig : Word)
    (hu : u.length=CurvePoint.size P.val.curve) (hs : sig.length=CurvePoint.size P.val.curve) :
    (stage P).M.run (input P r u sig) =
      (CurveScalar.machine P.val.curve P.val.q.log2).M.run (encodeTuple [toBits (W P) (P.val.q-r.val),u,sig]) := by
  let ws := [toBits (W P) r.val,u,sig]
  have lens : ws.map List.length=slots P := by simp [ws,slots,hu,hs]
  have diff := RSAHashDifference.run_machine false (W P) P.val.q r.val (by simp [W])
    Nat.lt_log2_self (r.isLt.trans Nat.lt_log2_self) (by intro _; exact r.isLt.le)
  have a := save_run (slots P) (subtractArg P) (RSAHashUnitBranch.diff false (W P)) ws
    (toBits (W P) (P.val.q-r.val)) lens (by simpa [subtractArg,eval,ws,RSAHashUnitBranch.diff] using diff)
  have b := route_run (W P::slots P) (tuple [.reg 0,.reg 2,.reg 3]) (toBits (W P) (P.val.q-r.val)::ws)
    (by simp [lens])
  have b' : _ = PMF.pure (encodeTuple [toBits (W P) (P.val.q-r.val),u,sig]) :=
    b.trans (by simp [ws,eval_tuple,eval])
  exact (followed _ _ _ _ a).trans (followed _ _ _ _ b')

theorem extracts (P : Certified.Params) (a b r : Scalar P) (sig : Word) (ok : Accepts P a (r+b) sig) :
    (stage P).M.run (input P r (P.val.g1 a.val) sig) = PMF.pure (P.val.g1 (a.val*b.val%P.val.q)) := by
  have keep := ok
  obtain ⟨sg,e,_⟩ := keep
  have hs : sig.length = CurvePoint.size P.val.curve := e ▸ CurvePoint.point_len _ _
  rw [arithmetic P r (P.val.g1 a.val) sig (CurvePoint.point_len _ (point P a.val)) hs]
  have actual := BLSExtraction.marked_extract P (Target.faithful P) a b r sig ok
  have read : P.val.curve.encPoint (BLSExtraction.readPoint P sig) = sig := by
    rw [e,show BLSExtraction.readPoint P (P.val.g1 sg.val) = point P sg.val from
      BLSExtraction.read_encoded P _ (point_reduced P _)]
    rfl
  simpa only [BLSExtraction.extractInput,CurveRound.registers,read,W,show P.val.curve.encPoint (point P a.val) = P.val.g1 a.val from rfl] using actual

end Foundations.BLSFinalCurve
