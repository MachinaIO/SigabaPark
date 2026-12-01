import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier

/-! The adversary's master-message branch receives a field word and the
public twist challenge. It computes the exponent by modular powering,
multiplies the base generator, and evaluates the supplied pairing. -/
namespace Foundations.BonehBoyen.MasterMachine
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot

def width (d : ℕ) := (d+1).log2+1
def sizes (P : CP) := [CurveField.W P.val.q,4*P.val.curve.width+1]
def exponent (P : CP) (d : ℕ) := tuple [.literal (CurveField.word P.val.q P.val.q),.literal (CurveField.word P.val.q 1),
  .reg 0,.literal (toBits (width d) (d+1))]
def base (P : CP) := tuple [.take (P.val.q.log2+1) (.reg 0),PuncturedTape.gen P,PuncturedTape.zero P]
noncomputable def stage (P : CP) (d : ℕ) (E : Evaluator P.val) :=
  let ks := sizes P
  let ks' := CurveField.W P.val.q::ks
  ShamirRoot.seq (save ks (exponent P d) (LogFieldShift.power (CurveField.W P.val.q) (width d)))
    (ShamirRoot.seq (save ks' (base P) (CurveScalar.machine P.val.curve P.val.q.log2))
      (ShamirRoot.seq (route (CurvePoint.size P.val.curve::ks') (tuple [.reg 0,.reg 3])) ⟨E.machine,E.machine.cost,le_rfl⟩))

theorem run (P : CP) (d : ℕ) (E : Evaluator P.val) (m h : F P) :
    (stage P d E).M.run (encodeTuple [CurveField.word P.val.q m.val,P.val.g2 h.val]) =
      PMF.pure (P.val.gt (h*m^(d+1)).val) := by
  let ws := [CurveField.word P.val.q m.val,P.val.g2 h.val]
  let v := m^(d+1)
  have len : ws.map List.length=sizes P := by simp [ws,sizes,AdditivePad.word,SearchWrapper.twistLen]
  have hp := (prime P).out.one_lt
  have hpw := CurveField.pow_run P.val.q (width d) 1 m.val (d+1) hp (ZMod.val_lt m) (Nat.lt_log2_self)
  have hv : v.val=m.val^(d+1)%P.val.q := by
    rw [←ZMod.val_natCast, Nat.cast_pow,ZMod.natCast_zmod_val] 
  have pow : (LogFieldShift.power (CurveField.W P.val.q) (width d)).M.run (eval id (encodeTuple ws) ws (exponent P d))
      =PMF.pure (CurveField.word P.val.q v.val) := by
    simpa only [ws,exponent,eval_tuple,eval,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some,
      AccumulatorPower.input,AdditivePad.word,hv,one_mul,List.map_id] using hpw
  let z := CurveField.word P.val.q v.val::ws
  have lz : z.map List.length=CurveField.W P.val.q::sizes P := by simp [z,len,AdditivePad.word]
  have scalar : (CurveScalar.machine P.val.curve P.val.q.log2).M.run (eval id (encodeTuple z) z (base P))=PMF.pure (P.val.g1 v.val) := by
    have t := (clock P v 1 0).2
    have cut : (CurveField.word P.val.q v.val).take (P.val.q.log2+1)=toBits (P.val.q.log2+1) v.val :=
      ModArith.take_toBits _ _ _ (by change P.val.q.log2+1≤P.val.q.size+1; have := Nat.lt_size.mpr (Nat.log2_self_le (by omega : P.val.q≠0));omega)
    simpa [base,z,cut,eval_tuple,eval,PuncturedTape.gen,PuncturedTape.zero] using t
  have la : (P.val.g1 v.val::z).map List.length=CurvePoint.size P.val.curve::CurveField.W P.val.q::sizes P := by
    rw [List.map_cons,lz,show (P.val.g1 v.val).length=CurvePoint.size P.val.curve from CurvePoint.point_len ..]
  have e := E.law (⟨v.val,ZMod.val_lt v⟩ : Fin P.val.q) (⟨h.val,ZMod.val_lt h⟩ : Fin P.val.q)
  change E.machine.run (encodeTuple [P.val.g1 v.val,P.val.g2 h.val])=PMF.pure _ at e
  have target := CertifiedOutput.master P m h m d rfl
  change (stage P d E).M.run (encodeTuple ws)=_
  rw [stage,followed _ _ _ _ (save_run _ _ _ _ _ len pow),followed _ _ _ _ (save_run _ _ _ _ _ lz scalar),
    followed _ _ _ _ (route_run _ _ _ la)]
  exact e.trans (congrArg PMF.pure target)
end Foundations.BonehBoyen.MasterMachine
