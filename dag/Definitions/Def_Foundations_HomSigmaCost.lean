import Definitions.Def_Foundations_HomSigmaProtocol
import Definitions.Def_Foundations_GQIDStageCost
/-! # Uniform cost of homomorphism compilation
The bound includes each supplied machine's clock and description, the
encoded identity, and the widths of the group, target, scalars and header. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
namespace Foundations.HomSigmaCost
open SigabaNeo SigabaNeo.Tape.Prog Cslib MerkleBounds HomSigmaTape
open RSAHashStages RSAHashWires ShamirRoot GQCost SigmaShares
abbrev Input := Kit × ℕ
def sz (i : Input) := i.2+i.1.group+i.1.target+i.1.challenge+i.1.magnitude+i.1.identity.length+
  i.1.sample.cost+i.1.hom.cost+i.1.actG.cost+i.1.actH.cost+i.1.divide.cost+i.1.scalar.cost+i.1.member.cost
abbrev P := Poly sz
private theorem callB (ks : Input → List ℕ) (arg : Input → Expr) (M : Input → Machine)
    (n : P (fun i => bytes (ks i))) (w : P (fun i => width (bytes (ks i)) (ks i) (arg i)))
    (m : P (fun i => (M i).cost)) : P (fun i => (call (ks i) (arg i) (M i)).bound) := sqStage (rt _ _ n w) m
private theorem bindB (ks : Input → List ℕ) (arg : Input → Expr) (M : Input → Machine) (body : Input → Stage)
    (n : P (fun i => bytes (ks i))) (w : P (fun i => width (bytes (ks i)) (ks i) (arg i)))
    (m : P (fun i => (M i).cost)) (b : P (fun i => (body i).bound)) :
    P (fun i => (bindOp (ks i) (arg i) (M i) (body i)).bound) := sqStage (sv _ _ _ n w m) b
private theorem dim0 : P (fun i => i.2) := linear (fun i => by unfold sz;omega)
private theorem dim1 : P (fun i => i.1.group) := linear (fun i => by unfold sz;omega)
private theorem dim2 : P (fun i => i.1.target) := linear (fun i => by unfold sz;omega)
private theorem dim3 : P (fun i => i.1.challenge) := linear (fun i => by unfold sz;omega)
private theorem dim4 : P (fun i => i.1.magnitude) := linear (fun i => by unfold sz;omega)
private theorem dim5 : P (fun i => i.1.identity.length) := linear (fun i => by unfold sz;omega)
private theorem dim6 : P (fun i => i.1.sample.cost) := linear (fun i => by unfold sz;omega)
private theorem dim7 : P (fun i => i.1.hom.cost) := linear (fun i => by unfold sz;omega)
private theorem dim8 : P (fun i => i.1.actG.cost) := linear (fun i => by unfold sz;omega)
private theorem dim9 : P (fun i => i.1.actH.cost) := linear (fun i => by unfold sz;omega)
private theorem dim10 : P (fun i => i.1.divide.cost) := linear (fun i => by unfold sz;omega)
private theorem dim11 : P (fun i => i.1.scalar.cost) := linear (fun i => by unfold sz;omega)
private theorem dim12 : P (fun i => i.1.member.cost) := linear (fun i => by unfold sz;omega)
private theorem commitB : P (fun i => (HomSigmaTape.commit i.1 i.2).bound) := by
  unfold HomSigmaTape.commit
  apply bindB _ _ _ _ ?_ ?_ dim6 (bindB _ _ _ _ ?_ ?_ dim7 (rt _ _ ?_ ?_))
  all_goals simp only [sizes,Matrix.cons_val,Fin.isValue,bytes,width,tuple,outputPair,output1,act,extArg,firstField,secondField,limbs2,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact dim0 | exact dim1 | exact dim2 | exact dim3 | exact dim4 | exact dim5 | exact dim6 | exact dim7 | exact dim8 | exact dim9 | exact dim10 | exact dim11 | exact dim12 | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
private theorem respondB : P (fun i => (HomSigmaTape.respond i.1 i.2).bound) := by
  unfold HomSigmaTape.respond
  apply bindB _ _ _ _ ?_ ?_ dim8 (rt _ _ ?_ ?_)
  all_goals simp only [sizes,Matrix.cons_val,Fin.isValue,bytes,width,tuple,outputPair,output1,act,extArg,firstField,secondField,limbs2,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact dim0 | exact dim1 | exact dim2 | exact dim3 | exact dim4 | exact dim5 | exact dim6 | exact dim7 | exact dim8 | exact dim9 | exact dim10 | exact dim11 | exact dim12 | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
private theorem simulateB : P (fun i => (HomSigmaTape.simulate i.1 i.2).bound) := by
  unfold HomSigmaTape.simulate
  apply bindB _ _ _ _ ?_ ?_ dim6 (bindB _ _ _ _ ?_ ?_ dim7 (bindB _ _ _ _ ?_ ?_ dim9 (rt _ _ ?_ ?_)))
  all_goals simp only [sizes,Matrix.cons_val,Fin.isValue,bytes,width,tuple,outputPair,output1,act,extArg,firstField,secondField,limbs2,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact dim0 | exact dim1 | exact dim2 | exact dim3 | exact dim4 | exact dim5 | exact dim6 | exact dim7 | exact dim8 | exact dim9 | exact dim10 | exact dim11 | exact dim12 | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
private theorem extractB : P (fun i => (HomSigmaTape.extract i.1 i.2).bound) := by
  unfold HomSigmaTape.extract
  apply bindB _ _ _ _ ?_ ?_ dim10 (bindB _ _ _ _ ?_ ?_ dim11 (bindB _ _ _ _ ?_ ?_ dim8 (rt _ _ ?_ ?_)))
  all_goals simp only [sizes,Matrix.cons_val,Fin.isValue,bytes,width,tuple,outputPair,output1,act,extArg,firstField,secondField,limbs2,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact dim0 | exact dim1 | exact dim2 | exact dim3 | exact dim4 | exact dim5 | exact dim6 | exact dim7 | exact dim8 | exact dim9 | exact dim10 | exact dim11 | exact dim12 | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
private theorem decisionB : P (fun i => (HomSigmaTape.decision i.1 i.2).bound) := by
  have cmp : P (fun i => (GQTape.compareWords i.1.target).M.cost) := (cmp_bound dim2).of_le (fun _ => Stage.cost _)
  unfold HomSigmaTape.decision
  apply bindB _ _ _ _ ?_ ?_ dim7 (bindB _ _ _ _ ?_ ?_ dim9 (callB _ _ _ ?_ ?_ cmp))
  all_goals simp only [sizes,Matrix.cons_val,Fin.isValue,bytes,width,tuple,outputPair,output1,act,extArg,firstField,secondField,limbs2,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | assumption | exact dim0 | exact dim1 | exact dim2 | exact dim3 | exact dim4 | exact dim5 | exact dim6 | exact dim7 | exact dim8 | exact dim9 | exact dim10 | exact dim11 | exact dim12 | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
private theorem frame (ks : List ℕ) : (GQIDVerifier.layout ks).length=bytes ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change ((LamportCanonU.framePat (List.replicate k none))++GQIDVerifier.layout ks).length=_
    rw [List.length_append,LamportCanonU.frame_length,List.length_replicate,ih];simp [bytes];omega
private theorem verifyB : P (fun i => (HomSigmaTape.verify i.1 i.2).cost) := by
  let ks (i : Input) := sizes i.1 i.2 2
  have b : P (fun i => bytes (ks i)) := by
    unfold ks
    all_goals simp only [sizes,Matrix.cons_val,Fin.isValue,bytes,width,tuple,outputPair,output1,act,extArg,firstField,secondField,limbs2,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact dim0 | exact dim1 | exact dim2 | exact dim3 | exact dim4 | exact dim5 | exact dim6 | exact dim7 | exact dim8 | exact dim9 | exact dim10 | exact dim11 | exact dim12 | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
  have w : P (fun i => width (bytes (ks i)) (ks i) (.reg 4)) := by
    unfold ks
    all_goals simp only [sizes,Matrix.cons_val,Fin.isValue,bytes,width,tuple,outputPair,output1,act,extArg,firstField,secondField,limbs2,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact dim0 | exact dim1 | exact dim2 | exact dim3 | exact dim4 | exact dim5 | exact dim6 | exact dim7 | exact dim8 | exact dim9 | exact dim10 | exact dim11 | exact dim12 | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
  have code := SigmaGate.poly_bound ks (fun _ => .reg 4) (fun i => SigmaParallel.stage i.1.member)
    (fun i => decision i.1 i.2) (fun _ => encodeTuple [[false]]) b w dim12 decisionB (MerkleBounds.const _)
  obtain ⟨C,d,v⟩ := SigmaClosedGuard.uniform
  apply ((MerkleBounds.const C).mul (((b.add (code.of_le (fun _ => Stage.cost _))).add (MerkleBounds.const 1)).pow d)).of_le
  intro i
  simpa only [HomSigmaTape.verify,ks,frame] using v (GQIDVerifier.layout (ks i)) (SigmaGate.gated (ks i) (.reg 4) (SigmaParallel.stage i.1.member) (decision i.1 i.2) (encodeTuple [[false]])).M
private theorem sumF (J : Impl SigmaProtocol.sig) : SigmaProtocol.cost J =
    (J.machine 0).cost+(J.machine 1).cost+(J.machine 2).cost+(J.machine 3).cost+(J.machine 4).cost :=
  Fin.sum_univ_five (fun j => (J.machine j).cost)
theorem uniform : ∃ C d : ℕ,∀ (K : Kit) P,
    SigmaProtocol.cost (implementation K P)≤C*(sz (K,P)+1)^d := by
  obtain ⟨K,d,b⟩ := ((((commitB.add respondB).add verifyB).add extractB).add simulateB)
  refine ⟨K,d,fun kit P => ?_⟩
  rw [sumF]
  simp only [implementation,Matrix.cons_val,Fin.isValue,GQIDAlgorithms.fixed_cost]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Stage.cost _) (Stage.cost _)) _) (Stage.cost _)) (Stage.cost _)).trans (b (kit,P))
end Foundations.HomSigmaCost
