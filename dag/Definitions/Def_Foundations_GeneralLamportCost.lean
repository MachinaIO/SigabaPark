import Definitions.Def_Foundations_GeneralLamportGen
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! Uniform bounds for key generation and signing, including calls to the
encoder, PRF and one-way function and the descriptions of the native machines. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape.Prog GGMHM GlueP RevocationTree PRFOutputBlocks MerkleBounds

structure Resources where
  param : W
  level : ℕ
  v : ℕ
  p : PRF.Params
  I : Impl PRF.sig
  n : ℕ
  E : Machine
  G : Machine

namespace Resources
def size (a : Resources) := a.param.length+a.level+a.v+a.p.secBits+a.p.keyLen+a.p.inLen+a.p.outLen+
  a.n+a.E.cost+a.G.cost+(a.I.machine PRF.Alg.eval).cost
abbrev B := Poly size
theorem b_arg : B (fun a => a.param.length) := linear (fun a => by unfold size;omega)
theorem b_level : B (fun a => a.level) := linear (fun a => by unfold size;omega)
theorem b_message : B (fun a => a.v) := linear (fun a => by unfold size;omega)
theorem b_sec : B (fun a => a.p.secBits) := linear (fun a => by unfold size;omega)
theorem b_key : B (fun a => a.p.keyLen) := linear (fun a => by unfold size;omega)
theorem b_input : B (fun a => a.p.inLen) := linear (fun a => by unfold size;omega)
theorem b_width : B (fun a => a.p.outLen) := linear (fun a => by unfold size;omega)
theorem b_slots : B (fun a => a.n) := linear (fun a => by unfold size;omega)
theorem b_enc : B (fun a => a.E.cost) := linear (fun a => by unfold size;omega)
theorem b_ow : B (fun a => a.G.cost) := linear (fun a => by unfold size;omega)
theorem b_prf : B (fun a => (a.I.machine PRF.Alg.eval).cost) := linear (fun a => by unfold size;omega)

theorem pw : B (fun a => (PRF.paramsWord a.p).length) := by
  have h_b_sec := b_sec
  have h_b_key := b_key
  have h_b_input := b_input
  have h_b_width := b_width
  simp only [PRF.paramsWord,PRFMAC.length_four,unary,List.length_replicate]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem owpw : B (fun a => (owWord a.level a.p.outLen).length) := by
  have h_b_level := b_level
  have h_b_width := b_width
  simp only [owWord,IterOneWay.paramsWord,Lamport.owParams,PRFMAC.length_three,unary,List.length_replicate]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem req : B (fun a => requestBound a.p) := by
  have h_pw := pw
  have h_b_key := b_key
  have h_b_input := b_input
  unfold requestBound
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem eval : B (fun a => (Generator.evaluator a.I).cost) := by
  have h_b_prf := b_prf
  apply Poly.of_le _ (fun a : Resources => Call.single_cost (a.I.machine PRF.Alg.eval))
  unfold Call.singleCost
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem block : B (fun a => blockBound a.p a.I) := by
  have h_eval := eval
  have h_req := req
  unfold blockBound
  have ht := eval.of_le (fun a => (Generator.evaluator a.I).time_le_cost)
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem capacity : B (fun a => Batch.capacity (blockBound a.p a.I) (a.n+0)) := by
  have h_block := block
  have h_b_slots := b_slots
  unfold Batch.capacity
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem expansion : B (fun a => expandCost a.p a.I a.n) := by
  have hk := b_key
  have h_capacity := capacity
  have h_req := req
  have h_b_slots := b_slots
  have h_b_input := b_input
  have h_pw := pw
  have h_b_width := b_width
  have h_eval := eval
  have hrot := Poly.of_le (z := size) (by repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)) (fun a : Resources => Batch.rotate_cost (Batch.capacity (blockBound a.p a.I) (a.n+0)))
  have hid := Poly.of_le (z := size) (by repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)) (fun a : Resources => cost_idM_le (a.n*(2*a.p.outLen+1)))
  have hloop := Poly.of_le (z := size) (by repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)) (fun a : Resources => loopC_le (Batch.rotate (Batch.capacity (blockBound a.p a.I) (a.n+0))) (idM (a.n*(2*a.p.outLen+1))) (Batch.capacity (blockBound a.p a.I) (a.n+0)) a.n)
  unfold expandCost prepareCost
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem signCost : B (fun a => signerCost a.param a.v a.p a.I a.n a.E.cost) := by
  have h_b_arg := b_arg
  have h_b_message := b_message
  have h_b_width := b_width
  have h_b_slots := b_slots
  have h_b_enc := b_enc
  have h_b_key := b_key
  have h_expansion := expansion
  simp only [signerCost,startCost,selectorCost,cap,inputBound,pairBound,LamportGenU.swapCost,step,pcount,pcount_mvL,pcount_dropL]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

def mapBound (pw : W) (w n k : ℕ) :=
  let N := LamportEntryU.clock pw w n k
  KM*(N+4*(8*(N+1)+2)+((n+1)+(2*(5*(N+1)+2)+1))+2)^2+
    KL*(N+n+LamportMap.stepCost pw w N+LamportMap.finCost N+1)^8

noncomputable def genBound (a : Resources) :=
  let L := 2*a.param.length+1
  let pw := owWord a.level a.p.outLen
  500000*sampleCost a.p.keyLen L*(500000*((4*pairBound a.p.keyLen a.p.keyLen+15921400)*expandCost a.p a.I a.n)*
    (500000*enterCost pw a.p.outLen a.n a.p.keyLen*(500000*(mapBound pw a.p.outLen a.n a.p.keyLen*a.G.cost^6)*
      LamportGenU.swapCost (pairBound (a.n*(2*a.p.outLen+1)) a.p.keyLen))))

theorem gen_le (a : Resources) (ids : List W) (hn : ids.length=a.n) (hx : ∀ x∈ids,x.length=a.p.inLen) :
    (generator (2*a.param.length+1) a.level a.p a.I ids a.G).cost ≤ genBound a := by
  let chain (A B : Machine) (c d : ℕ) (hc : A.cost≤c) (hd : B.cost≤d) :=
    (Machine.cost_andThenLin_le_mul A B).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hc) hd)
  have hm (pw : W) (w n k : ℕ) : (LamportEntryU.mapper a.G pw w n k).cost ≤ mapBound pw w n k*a.G.cost^6 :=
    LamportMap.all_cost ..
  unfold genBound
  rw [← hn]
  exact chain _ _ _ _ (sample_cost ..) (chain _ _ _ _
    ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (expand_cost a.p a.I ids hx))) (chain _ _ _ _
    (enter_cost ..) (chain _ _ _ _ (hm ..) (LamportGenU.swap_cost ..))))

theorem mapClock : B (fun a => LamportEntryU.clock (owWord a.level a.p.outLen) a.p.outLen a.n a.p.keyLen) := by
  have h_owpw := owpw
  have h_b_width := b_width
  have h_b_slots := b_slots
  have h_b_key := b_key
  unfold LamportEntryU.clock
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem mapCost : B (fun a => mapBound (owWord a.level a.p.outLen) a.p.outLen a.n a.p.keyLen) := by
  have h_mapClock := mapClock
  have h_owpw := owpw
  have h_b_width := b_width
  have h_b_slots := b_slots
  unfold mapBound LamportMap.stepCost LamportMap.finCost
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem genCost : B (fun a => genBound a) := by
  have h_b_arg := b_arg
  have h_b_width := b_width
  have h_b_slots := b_slots
  have h_b_key := b_key
  have h_expansion := expansion
  have h_owpw := owpw
  have h_mapCost := mapCost
  have h_b_ow := b_ow
  unfold genBound sampleCost pairBound enterCost LamportEntryU.cap LamportGenU.swapCost pairBound
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

end Resources
end Foundations.GeneralLamport.Native
