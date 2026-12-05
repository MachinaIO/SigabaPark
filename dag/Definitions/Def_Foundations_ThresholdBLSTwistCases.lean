import Definitions.Def_Foundations_ThresholdBLSTwistAffine
import Definitions.Def_Foundations_GQTape

/-! Equality and vertical-chord tests on runtime twist coordinates. -/
namespace Foundations.ThresholdBLSTwistCases
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSQuadraticCode ThresholdBLSTwistAffine
variable (P : Certified.Params)

theorem wire_eq (x y : F2) (hx : BLSKeyEncoding.good P x) (hy : BLSKeyEncoding.good P y) :
    wire P x=wire P y ↔ x=y := by
  refine ⟨fun e => ?_,congrArg _⟩
  have hs := encodeTuple_injective e
  simp only [wire,CurveField.fields,List.map_cons,List.map_nil,List.cons.injEq] at hs
  have wide : P.val.p<2^(CurveField.W P.val.p) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have value (a : ℕ) (h : a<P.val.p) : val (CurveField.word P.val.p a)=a :=
    ModArith.toBits_lt_val (h.trans wide)
  exact Prod.ext (by simpa [value _ hx.1,value _ hy.1] using congrArg val hs.1)
    (by simpa [value _ hx.2,value _ hy.2] using congrArg val hs.2.1)

noncomputable def test := ShamirRoot.seq (GQTape.compareWords (size P)) (route [1] (.reg 0))

theorem test_run (x y : F2) (hx : BLSKeyEncoding.good P x) (hy : BLSKeyEncoding.good P y) :
    (test P).M.run (encodeTuple [wire P x,wire P y])=PMF.pure [decide (x=y)] := by
  have h := GQTape.compare_run (size P) (wire P x) (wire P y) (wire_len P x).le (wire_len P y).le
  rw [test,followed _ _ _ _ h,route_run [1] _ [[decide (wire P x=wire P y)]] (by simp)]
  simp [eval,wire_eq P x y hx hy]

noncomputable def equalX := ShamirRoot.seq (route (layout P 4) (tuple [.reg 0,.reg 2])) (test P)
theorem eq_run (x y z t : F2) (hx : BLSKeyEncoding.good P x) (hz : BLSKeyEncoding.good P z) :
    (equalX P).M.run (registers P [x,y,z,t])=PMF.pure [decide (x=z)] := by
  exact (followed _ _ _ _ (route_run (layout P 4) _ _ (lens P [x,y,z,t]))).trans (test_run P x z hx hz)

def plusY : ThresholdBLSQuadraticCode.Instr := ⟨.plus,.reg 1,.reg 3⟩
noncomputable def vertical := ShamirRoot.seq (compile P [plusY] 4)
  (ShamirRoot.seq (route (layout P 5) (tuple [.reg 0,.literal (wire P (0,0))])) (test P))

theorem vertical_run (x y z t : F2) (h : ∀ u∈[x,y,z,t],BLSKeyEncoding.good P u) :
    (vertical P).M.run (registers P [x,y,z,t])=PMF.pure [decide (F2.add P.val.p y t=(0,0))] := by
  have stepLaw := ThresholdBLSQuadraticCode.run P [plusY] [x,y,z,t] (by simp [Valid,plusY,Instr.OK,Source.OK]) h
  let v := F2.add P.val.p y t
  change (compile P [plusY] 4).M.run (registers P [x,y,z,t])=PMF.pure (registers P [v,x,y,z,t]) at stepLaw
  have select := route_run (layout P 5) (tuple [.reg 0,.literal (wire P (0,0))]) _ (lens P [v,x,y,z,t])
  have rs : (route (layout P 5) (tuple [.reg 0,.literal (wire P (0,0))])).M.run (registers P [v,x,y,z,t])=
      PMF.pure (encodeTuple [wire P v,wire P (0,0)]) := by simpa [registers,eval] using select
  have zero : BLSKeyEncoding.good P (0,0) := ⟨(Params.primes_of_check P.property.1).1.pos,(Params.primes_of_check P.property.1).1.pos⟩
  exact (followed _ _ _ _ stepLaw).trans ((followed _ _ _ _ rs).trans (test_run P v (0,0) (good P .plus y t) zero))

end Foundations.ThresholdBLSTwistCases
