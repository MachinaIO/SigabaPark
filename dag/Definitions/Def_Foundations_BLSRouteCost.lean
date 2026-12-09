import Definitions.Def_Foundations_BLSAccess
import Definitions.Def_Foundations_GQExtractCost

/-! # Uniform bounds for nested BLS wire routines -/
set_option maxRecDepth 4000
namespace Foundations.BLSRouteCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM Pairing BLSRecognition
open ShamirRoot MerkleBounds Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain
variable {ι : Type} {z : ι → ℕ}

def Controlled (z : ι → ℕ) (a : ι → ℕ → Stage) :=
  ∀ b : ι → ℕ, Poly z b → Poly z (fun i => (a i (b i)).bound)

theorem chainP {a c : ι → ℕ → Stage} (ha : Controlled z a) (hc : Controlled z c) :
    Controlled z (fun i b => chain (a i b) (c i)) := by
  intro b hb
  exact GQCost.sqStage (ha b hb) (hc _ (ha b hb))

theorem firstP {a : ι → ℕ → Stage} (h : Controlled z a) :
    Controlled z (fun i b => first b (a i b)) := by
  intro b hb
  exact GQExtractCost.carry hb (h b hb)

theorem admission {S : ι → ROM.Word → Prop} (R : (i : ι) → Recognizer (S i)) (hR : Poly z (fun i => (R i).machine.cost))
    {a : ι → ℕ → Stage} (ha : Controlled z a) :
    Controlled z (fun i b => BLSAdmission.stage (R i) b (a i b)) := by
  intro b hb
  let m := fun i => a i (b i)
  have hf := GQExtractCost.carry (a:=fun i => BLSVerifyMachine.evaluator (R i).machine) hb hR
  have dispatch {b' : ι → ℕ} (h : Poly z b') :
      Poly z (fun i => (route (b' i) [1,2,3] (BLSAdmission.dispatch (b' i))).bound) := by
    simp only [route,BLSAdmission.dispatch,tuple,cat,lit,framed,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have select {b' : ι → ℕ} (h : Poly z b') :
      Poly z (fun i => (route (b' i) [1,2,3] (BLSAdmission.selectOut (b' i))).bound) := by
    simp only [route,BLSAdmission.selectOut,blank,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have d := dispatch hf
  have f := GQExtractCost.carry (a:=m) d (ha b hb)
  exact GQCost.sqStage hf (GQCost.sqStage d (GQCost.sqStage f (select f)))

theorem openState : Controlled z (fun _ b => BLSQuotaPorts.openState b) := by
  intro b hb
  simp only [BLSQuotaPorts.openState,route,BLSQuotaPorts.openStateW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem gate : Controlled z (fun _ b => BLSQuotaPorts.gate b) := by
  intro b hb
  simp only [BLSQuotaPorts.gate,route,BLSQuotaPorts.gateW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem prepare : Controlled z (fun _ b => BLSQuotaPorts.prepare b) := by
  intro b hb
  simp only [BLSQuotaPorts.prepare,route,BLSQuotaPorts.prepareW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem openReply : Controlled z (fun _ b => BLSQuotaPorts.openReply b) := by
  intro b hb
  simp only [BLSQuotaPorts.openReply,route,BLSQuotaPorts.openReplyW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem saveReply (flag : Bool) : Controlled z (fun _ b => BLSQuotaPorts.saveReply b flag) := by
  intro b hb
  cases flag <;> simp only [BLSQuotaPorts.saveReply,route,BLSQuotaPorts.saveReplyW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem grant : Controlled z (fun _ b => BLSFuelMachine.grant b) := by
  intro b hb
  simp only [BLSFuelMachine.grant,route,BLSFuelMachine.grantW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem openResult : Controlled z (fun _ b => BLSFuelMachine.openResult b) := by
  intro b hb
  simp only [BLSFuelMachine.openResult,route,BLSFuelMachine.openResultW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem save : Controlled z (fun _ b => BLSFuelMachine.save b) := by
  intro b hb
  simp only [BLSFuelMachine.save,route,BLSFuelMachine.saveW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem fetchArgs : Controlled z (fun _ b => BLSAccess.fetchArgs b) := by
  intro b hb
  simp only [BLSAccess.fetchArgs,route,BLSAccess.fetchArgsW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem publicKey : Controlled z (fun _ b => BLSAccess.publicKey b) := by
  intro b hb
  simp only [BLSAccess.publicKey,route,BLSAccess.publicKeyW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem dropFuel : Controlled z (fun _ b => BLSAccess.dropFuel b) := by
  intro b hb
  simp only [BLSAccess.dropFuel,route,BLSAccess.dropFuelW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem pairGate : Controlled z (fun _ b => BLSTerminalPorts.pairGate b) := by
  intro b hb
  simp only [BLSTerminalPorts.pairGate,route,BLSTerminalPorts.pairGateW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem messageGate : Controlled z (fun _ b => BLSTerminalPorts.messageGate b) := by
  intro b hb
  simp only [BLSTerminalPorts.messageGate,route,BLSTerminalPorts.messageGateW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem scalarInput : Controlled z (fun _ b => BLSTerminalPorts.scalarInput b) := by
  intro b hb
  simp only [BLSTerminalPorts.scalarInput,route,BLSTerminalPorts.scalarInputW,tuple,framed,cat,lit,blank,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem repack : Controlled z (fun _ b => BLSFuelMachine.repack b) := chainP openResult save

theorem wrap {m : ι → Machine} (hm : Poly z (fun i => (m i).cost)) :
    Controlled z (fun i b => BLSFuelMachine.wrap b (m i)) := by
  apply chainP openState (chainP grant _)
  apply admission (fun _ => BLSFuelMachine.nonempty) (MerkleBounds.const _)
  exact chainP (firstP (a:=fun i _ => BLSVerifyMachine.evaluator (m i)) (fun _ _ => hm)) repack

theorem fetch : Controlled z (fun _ b => BLSAccess.fetch b) :=
  chainP openState (chainP fetchArgs (firstP publicKey))

theorem exitStage {m : ι → Machine} (hm : Poly z (fun i => (m i).cost)) :
    Controlled z (fun i b => BLSAccess.finish b (m i)) := by
  apply chainP openState
  exact fun b hb => GQCost.sqStage (dropFuel b hb) hm

end Foundations.BLSRouteCost
