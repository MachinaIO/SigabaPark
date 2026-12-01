import Definitions.Def_Foundations_ThresholdBLSTwistScalar
import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier
import Definitions.Def_Foundations_BonehBoyenGraphCipher

/-! Runtime public-key production at selective target registration. The KDF
client fixes its setup coins before interaction. For a newly selected identity
the machine computes the shifted twist coordinate and emits all three public
key fields. Curve points are supplied on the packet as group words. -/
namespace Foundations.BonehBoyen.SelectPublic
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing PuncturedPoints
open ShamirRoot RSAHashWires RSAHashStages
local instance (P : CP) : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩
def sizes (P : CP) := [P.val.q.log2+1,4*P.val.curve.width+1,4*P.val.curve.width+1,4*P.val.curve.width+1,2*P.val.curve.width*P.val.n]
def args := tuple [.reg 0,.reg 2,.reg 3]
noncomputable def stage (P : CP) := ShamirRoot.seq
  (save (sizes P) args (ThresholdBLSTwistScalar.machine P P.val.q.log2))
  (route ((4*P.val.curve.width+1)::sizes P) (tuple [.reg 2,.reg 0,.reg 5]))
def input (P : CP) (i a κ w : F P) := [toBits (P.val.q.log2+1) i.val,
  P.val.g2 a.val,P.val.g2 (-a).val,P.val.g2 κ.val,P.val.gt w.val]
def pk (P : CP) (i a κ w : F P) := encodeTuple [P.val.g2 a.val,P.val.g2 (κ-a*i).val,P.val.gt w.val]

theorem linear (P : CP) (i x y : F P) :
    (ThresholdBLSTwistScalar.machine P P.val.q.log2).M.run
      (encodeTuple [toBits (P.val.q.log2+1) i.val,P.val.g2 x.val,P.val.g2 y.val]) =
      PMF.pure (P.val.g2 (y+i*x).val) := by
  let G := ThresholdBLSTwistCurve.generator P
  have e := ThresholdBLSTwistScalar.run P P.val.q.log2 i.val (x.val • G) (y.val • G) (i.val_lt.trans Nat.lt_log2_self)
  have wire (z : F P) : P.val.encTwist (ThresholdBLSTwistCurve.raw P (z.val • G))=P.val.g2 z.val :=
    congrArg P.val.encTwist (CertifiedVerifier.raw_t P _).symm
  have eq : y.val • G+i.val • (x.val • G)=(y+i*x).val • G := by
    rw [smul_smul,←add_nsmul,ZMod.val_add,ZMod.val_mul]
    simp only [Nat.add_mod_mod]
    exact CertifiedVerifier.reduce P _
  simpa only [ThresholdBLSTwistRound.registers,wire,eq] using e

theorem run (P : CP) (i a κ w : F P) :
    (stage P).M.run (encodeTuple (input P i a κ w))=PMF.pure (pk P i a κ w) := by
  let xs := input P i a κ w
  have hl : xs.map List.length=sizes P := by simp [xs,input,sizes,SearchWrapper.twistLen,DBDHWrapper.gt_length]
  have calc₁ := linear P i (-a) κ
  rw [show κ+i*(-a)=κ-a*i by ring] at calc₁
  have one := save_run (sizes P) args (ThresholdBLSTwistScalar.machine P P.val.q.log2) xs _ hl
    (show (ThresholdBLSTwistScalar.machine P P.val.q.log2).M.run (eval id (encodeTuple xs) xs args)=_ from calc₁)
  rw [stage,followed _ _ _ _ one,route_run _ _ _ (by simp [SearchWrapper.twistLen,hl])]
  rfl

theorem selected (P : CP) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (a κ w i : F P) (id x y k : Word) (bit : Bool) (legal : IBE.IsId p id) (read : decode id=some i) :
    ((stage P).M.run (encodeTuple (input P i a κ w))).map (fun out => (out,some (i,false))) =
      SelectiveKDF.responder P p C decode κ a w x y k bit (IBE.selSelectOp,id) none := by
  simp [run,SelectiveKDF.responder,legal,read,pk]
end Foundations.BonehBoyen.SelectPublic
