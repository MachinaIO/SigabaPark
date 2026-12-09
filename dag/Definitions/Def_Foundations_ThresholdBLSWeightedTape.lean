import Definitions.Def_Foundations_ThresholdBLSLinear
import Definitions.Def_Foundations_BLSVerifyMachine

/-! A weighted accumulator reuses the concrete scalar tape; it needs only the wire point,
the public scalar weight and the previous accumulator. -/
namespace Foundations.ThresholdBLSWeightedTape
open SigabaNeo Cslib Pairing ThresholdBLSLinear BLSArithmetic
variable (P : Certified.Params)

def registers (c : F P) (s acc : W) := encodeTuple (CurveRound.registers P.val.curve P.val.q.log2 c.val
  (BLSExtraction.readPoint P s) (BLSExtraction.readPoint P acc))

theorem step (c x y : F P) : (CurveScalar.machine P.val.curve P.val.q.log2).M.run
    (registers P c (encode P x) (encode P y)) = PMF.pure (encode P (y+c*x)) := by
  let C := P.val.curve
  have hc := valid P
  letI : Fact C.p.Prime := ⟨hc.1⟩
  let G := CurveOrder.gen C hc
  have read (v : F P) : BLSExtraction.readPoint P (encode P v)=point P v.val :=
    BLSExtraction.read_encoded P _ (point_reduced P _)
  have raw (n : ℕ) : point P n = CurveModel.raw C (n • G) := CurveOrder.scalar_gen C hc n
  have hn := (ZMod.val_lt c).trans (Nat.lt_log2_self (n:=P.val.q))
  rw [registers,read,read,CurveScalar.run _ hc.2.1 hc.2.2.2.1 _ _ _ _ hn (point_reduced ..) (point_reduced ..)]
  apply congrArg PMF.pure
  rw [raw,raw,CurveModel.raw_aux C hc.2.1 _ _ hn,smul_smul,←add_nsmul,←raw]
  apply (CurveOrder.encoded_eq C hc _ _).2
  change (y.val + c.val*x.val) % P.val.q = (y+c*x).val % P.val.q
  simp [ZMod.val_add,ZMod.val_mul,Nat.add_mod]

noncomputable def run : List (F P × W) → W → PMF W
  | [],acc => PMF.pure acc
  | (c,w)::xs,acc => ((CurveScalar.machine P.val.curve P.val.q.log2).M.run (registers P c w acc)).bind (run xs)

theorem batch (xs : List (F P × F P)) (y : F P) :
    run P (xs.map fun (c,x) => (c,encode P x)) (encode P y) =
      PMF.pure (encode P (y+(xs.map fun v => v.1*v.2).sum)) := by
  induction xs generalizing y with
  | nil => simp [run]
  | cons x xs ih =>
    obtain ⟨c,x⟩ := x
    simp [run,step,PMF.pure_bind,ih,add_assoc]

noncomputable def work (count : ℕ) := count*(CurveScalar.machine P.val.curve P.val.q.log2).M.cost

theorem work_le (count : ℕ) : work P count ≤count*CurveScalar.bound P.val.curve P.val.q.log2 :=
  Nat.mul_le_mul_left _ (CurveScalar.machine_cost ..)

theorem verify_cost : ∃ K d : ℕ,∀ (E : BonehBoyen.Evaluator P.val),
    (BLSVerifyMachine.verify (BLSVerifyMachine.inputLen P) (BLSVerifyMachine.targetLen P) E.machine).M.cost ≤
      K*(BLSVerifyMachine.inputLen P+BLSVerifyMachine.targetLen P+E.machine.cost+1)^d := by
  obtain ⟨K,d,h⟩ := BLSVerifyMachine.uniform_cost
  exact ⟨K,d,fun E => h _ _ E.machine⟩

end Foundations.ThresholdBLSWeightedTape
