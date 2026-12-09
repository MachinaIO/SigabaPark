import Definitions.Def_Foundations_ThresholdBLSTwistPorts

/-! Chord and tangent of the certified twist on encoded machine registers. -/
namespace Foundations.ThresholdBLSTwistAffine
open SigabaNeo SigabaNeo.Tape.Prog Turing Pairing Cslib
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSQuadratic ThresholdBLSQuadraticCode ThresholdBLSTwistPorts
variable (P : Certified.Params)
def chord : List ThresholdBLSQuadraticCode.Instr := [
  ⟨.minus,.reg 3,.reg 1⟩,
  ⟨.minus,.reg 3,.reg 1⟩,
  ⟨.inverse,.reg 0,.reg 0⟩,
  ⟨.times,.reg 2,.reg 0⟩,
  ⟨.times,.reg 0,.reg 0⟩,
  ⟨.minus,.reg 0,.reg 5⟩,
  ⟨.minus,.reg 0,.reg 8⟩,
  ⟨.minus,.reg 7,.reg 0⟩,
  ⟨.times,.reg 4,.reg 0⟩,
  ⟨.minus,.reg 0,.reg 10⟩]
def tangent : List ThresholdBLSQuadraticCode.Instr := [
  ⟨.times,.reg 0,.reg 0⟩,
  ⟨.times,.literal (3,0),.reg 0⟩,
  ⟨.plus,.reg 0,.literal P.val.twistA⟩,
  ⟨.plus,.reg 4,.reg 4⟩,
  ⟨.inverse,.reg 0,.reg 0⟩,
  ⟨.times,.reg 2,.reg 0⟩,
  ⟨.times,.reg 0,.reg 0⟩,
  ⟨.minus,.reg 0,.reg 7⟩,
  ⟨.minus,.reg 0,.reg 10⟩,
  ⟨.minus,.reg 9,.reg 0⟩,
  ⟨.times,.reg 4,.reg 0⟩,
  ⟨.minus,.reg 0,.reg 12⟩]

def program (tangentCase : Bool) := if tangentCase then tangent P else chord
def registers (v : List F2) := encodeTuple (v.map (wire P))
noncomputable def machine (tangentCase : Bool) :=
  let prog := program P tangentCase
  ShamirRoot.seq (compile P prog 4)
    (ShamirRoot.seq (route (layout P (prog.length+4)) (.cat (.reg 3) (.reg 0))) (pack P))

def result (tan : Bool) (x y z t : F2) :=
  let plus := F2.add P.val.p
  let sub := F2.sub P.val.p
  let mul := F2.mul P.val.p
  let inv := F2.inv P.val.p
  let m := if tan then mul (plus (mul (3,0) (mul x x)) P.val.twistA) (inv (plus y y))
           else mul (sub t y) (inv (sub z x))
  let X := sub (sub (mul m m) x) z
  (X,sub (mul m (sub x X)) y)

theorem coefficient : BLSKeyEncoding.good P P.val.twistA := by
  have h := P.property.1
  simp only [Params.check,Bool.and_eq_true] at h
  have t := h.1.2
  simp only [Params.twistOK,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true,
    F2.reduced,decide_eq_true_eq] at t
  exact t.1.1.1.1.1.1

theorem length (prog : List ThresholdBLSQuadraticCode.Instr) (v : List F2) :
    (execute P prog v).length=prog.length+v.length := by
  induction prog generalizing v with
  | nil => simp [execute]
  | cons i is ih => simp [execute,ih];omega

theorem run (tan : Bool) (x y z t : F2) (hx : BLSKeyEncoding.good P x) (hy : BLSKeyEncoding.good P y)
    (hz : BLSKeyEncoding.good P z) (ht : BLSKeyEncoding.good P t) :
    (machine P tan).M.run (registers P [x,y,z,t])=PMF.pure (P.val.encTwist (some (result P tan x y z t))) := by
  have three : BLSKeyEncoding.good P (3,0) := ⟨(BLSArithmetic.valid P).2.1,(Params.primes_of_check P.property.1).1.pos⟩
  have ok : Valid P (program P tan) 4 := by
    cases tan <;> simp [program,chord,tangent,Valid,Instr.OK,Source.OK,coefficient,three]
  let rows := execute P (program P tan) [x,y,z,t]
  have h := ThresholdBLSQuadraticCode.run P (program P tan) [x,y,z,t] ok (by simpa using And.intro hx ⟨hy,hz,ht⟩)
  have hl : (rows.map (wire P)).map List.length=layout P ((program P tan).length+4) := by
    rw [lens,length];rfl
  change (compile P (program P tan) 4).M.run (registers P [x,y,z,t])=PMF.pure (encodeTuple (rows.map (wire P))) at h
  rw [machine,followed _ _ _ _ h,followed _ _ _ _ (route_run _ _ _ hl)]
  have args : eval id (encodeTuple (rows.map (wire P))) (rows.map (wire P)) (.cat (.reg 3) (.reg 0)) =
      wire P (result P tan x y z t).1 ++ wire P (result P tan x y z t).2 := by
    cases tan <;> rfl
  rw [args,pack_run]

end Foundations.ThresholdBLSTwistAffine
