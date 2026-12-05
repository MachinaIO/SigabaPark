import Definitions.Def_Foundations_IDNormalizedWrapper
/-! # Full native normalized-client cost in the original parameters
The bound charges the public parameter encoding, both verification algorithms,
the original machine, the supplied transcript capacity and the slot count. -/
namespace Foundations.IDNormalizedCost
open SigabaNeo MerkleBounds IDNormalizedPorts
structure Job where
  k : Config
  A : Machine 4
  vk : List Bool
  ts : List (List Bool)
  key : vk.length ≤ k.keySize
  supply : (encodeTuple ts).length ≤ k.U
def size (i : Job) := i.A.cost+i.k.T+i.k.U+i.k.h+i.k.r+i.k.keySize+
  (ID.paramsWord i.k.p).length+(i.k.I.machine ID.Alg.verify1).cost+(i.k.I.machine ID.Alg.verify2).cost
theorem param : Poly size (fun i => stateSize i.k) ∧ Poly size (fun i => N i.k) ∧
    Poly size (fun i => IDCheckedRegisters.size (cfg i.k)) := by
  have t : Poly size (fun i => i.k.T) := linear (by intro i;unfold size;omega)
  have u : Poly size (fun i => i.k.U) := linear (by intro i;unfold size;omega)
  have h : Poly size (fun i => i.k.h) := linear (by intro i;unfold size;omega)
  have r : Poly size (fun i => i.k.r) := linear (by intro i;unfold size;omega)
  have k : Poly size (fun i => i.k.keySize) := linear (by intro i;unfold size;omega)
  have p : Poly size (fun i => (ID.paramsWord i.k.p).length) := linear (by intro i;unfold size;omega)
  have a : Poly size (fun i => (i.k.I.machine ID.Alg.verify1).cost) := linear (by intro i;unfold size;omega)
  have b : Poly size (fun i => (i.k.I.machine ID.Alg.verify2).cost) := linear (by intro i;unfold size;omega)
  have S : Poly size (fun i => stateSize i.k) := by
    unfold stateSize IDRegisterWidth.cap
    repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have n : Poly size (fun i => N i.k) := (const 8).mul (((t.add S).add h).add (const 1))
  exact ⟨S,n,(((((n.add r).add h).add p).add a).add b)⟩
theorem processor (ch : Fin 4) : Poly size (fun i => (pre i.k ch).cost) ∧
    Poly size (fun i => (post i.k ch).cost) := by
  obtain ⟨_,n,cn⟩ := param
  have r : Poly size (fun i => i.k.r) := linear (by intro i;unfold size;omega)
  let pack := fun i : Job => IDStateRouter.pack.gate ⟨⟨N i.k,i.k.r⟩,[]⟩
  obtain ⟨P,e,F⟩ := IDStateRouter.pack.cost
  have pp : Poly size (fun i => (pack i).bound) := ((const P).mul (((n.add r).add (const 1)).pow e)).of_le
    (by intro i;simpa [pack,IDStateRouter.size,IDRequestRoute.size] using F ⟨⟨N i.k,i.k.r⟩,[]⟩)
  obtain ⟨B,d,E⟩ := IDChallengePort.cost
  have pc := pp.of_le (fun i => (pack i).cost)
  have gate : Poly size (fun i => (IDChallengePort.gate ⟨(pack i).bound,i.k.r⟩ ch).cost) :=
    ((const B).mul (((pp.add r).add (const 1)).pow d)).of_le (fun i => E _ ch)
  obtain ⟨Q,f,H⟩ := (IDVerifiedTransition.install ch).cost
  exact ⟨(((const 500000).mul pc).mul gate).of_le (fun i => Machine.cost_andThenLin_le_mul ..),
    ((const Q).mul ((cn.add (const 1)).pow f)).of_le (fun i => (((IDVerifiedTransition.install ch).gate (cfg i.k)).cost).trans (H _))⟩
theorem carrier_fee {n : ℕ} (b : Machine) (f g : Fin n → Machine) :
    (IDCarrier.scan b (IDCarrier.all f g)).cost≤b.cost+∑ o,((f o).cost+(g o).cost) := by
  simpa only [IDCarrier.all,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_def,Finset.sum_add_distrib] using
    (IDCarrier.holds b (IDCarrier.all f g)).2.2
attribute [local irreducible] pre post
set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
theorem uniform : ∃ K d : ℕ,∀ i : Job,(IDNormalizedWrapper.machine i.k i.A i.vk i.ts).cost≤K*(size i+1)^d := by
  let w := fun i : Job => IDCheckedRegisters.store i.vk (IDSessionResume.initial i.k.r i.k.h i.ts)
  have ws : Poly size (fun i => (w i).length) := param.1.of_le fun i =>
    stateFit i.k _ _ i.key (IDSessionSpace.fresh _ _ _ _ _ i.supply)
  have fees (s : Finset (Fin 4)) : Poly size (fun i => ∑ o ∈ s,((pre i.k o).cost+(post i.k o).cost)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=size) 0)
    | insert j s hj ih => simpa only [Finset.sum_insert hj] using (((processor j).1.add (processor j).2).add ih)
  have fee := fees Finset.univ
  have car : Poly size (fun i => (carrier i.k).cost) := ((processor 0).1.add fee).of_le
    (fun i => carrier_fee (pre i.k 0) (pre i.k) (post i.k))
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have l : Poly size (fun i => IDNormalizedWrapper.L i.k) := by
    have u : Poly size (fun i => i.k.U) := linear (by intro i;unfold size;omega)
    have h : Poly size (fun i => i.k.h) := linear (by intro i;unfold size;omega)
    exact (u.add ((const 2).mul h)).add (const 4)
  have h : Poly size (fun i => i.k.h) := linear (by intro i;unfold size;omega)
  let job := fun i : Job => (⟨i.A,ports i.k,w i,IDNormalizedWrapper.L i.k⟩ : IDWholeCost.Job 4 1)
  have z : Poly size (fun i => IDWholeCost.size (job i)) := by
    dsimp only [IDWholeCost.size,IDWholeCost.fees,job,ports]
    exact ((((((a.add car).add fee).add ws).add l).add h).add param.1)
  obtain ⟨K,d,E⟩ := IDWholeCost.uniform 4 1
  exact ((const K).mul ((z.add (const 1)).pow d)).of_le fun i => E (job i)
end Foundations.IDNormalizedCost
