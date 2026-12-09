import Definitions.Def_Foundations_IDMarkedClient
import Definitions.Def_Foundations_IDNormalizedCost
/-! # Original-parameter cost of the entire marked-slot machine
The cost includes the selected slot's unary encoding, the private challenge
generator, the reply capacity and the two native public verification machines. -/
namespace Foundations.IDMarkedCost
open SigabaNeo MerkleBounds IDHostCircuit IDNormalizedPorts IDMarkedFamily
structure Job where
  i : Setting
  A : Machine 4
  vk : W
  key : vk.length≤ i.k.keySize
def basic (v : Job) : IDNormalizedCost.Job := ⟨v.i.k,v.A,v.vk,[],v.key,Nat.zero_le _⟩
def size (v : Job) := IDNormalizedCost.size (basic v)+v.i.lim
private theorem liftBasic {f : IDNormalizedCost.Job → ℕ} (p : Poly IDNormalizedCost.size f) :
    Poly size (fun i => f (basic i)) := by
  obtain ⟨K,d,F⟩ := p
  refine ⟨K,d,fun i => (F _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  unfold size;omega
private theorem len : Poly size (fun v => v.i.lim) := linear (by intro v;unfold size;omega)
private theorem r : Poly size (fun v => v.i.k.r) := linear (by intro v;simp only [size,IDNormalizedCost.size,basic];omega)
private theorem h : Poly size (fun v => v.i.k.h) := linear (by intro v;simp only [size,IDNormalizedCost.size,basic];omega)
private theorem b : Poly size (fun v => N0 v.i) := by
  have t : Poly size (fun v => v.i.k.T) := linear (by intro v;simp only [size,IDNormalizedCost.size,basic];omega)
  exact (const 8).mul (((t.add (liftBasic IDNormalizedCost.param.1)).add len).add (const 1))
private theorem dfee (ch : Fin 4) : Poly size (fun v => (D v.i ch).cost) := by
  let gate := fun v : Job => IDStateRouter.pack.gate ⟨⟨N0 v.i,v.i.k.r⟩,unary v.i.j⟩
  have tag := r.of_le (f:=fun v => (unary v.i.j).length) (by intro v;simpa [unary] using v.i.j.isLt.le)
  obtain ⟨K,d,F⟩ := IDStateRouter.pack.cost
  have p : Poly size (fun v => (gate v).bound) := ((const K).mul ((((b.add r).add tag).add (const 1)).pow d)).of_le
    fun v => F ⟨⟨N0 v.i,v.i.k.r⟩,unary v.i.j⟩
  obtain ⟨L,e,H⟩ := IDRequestRoute.uniform
  have rt := ((const L).mul (((p.add r).add (const 1)).pow e)).of_le
    (f:=fun v => (((IDRequestRoute.route true ch).gate ⟨(gate v).bound,v.i.k.r⟩).M).cost)
    (fun v => H _ true ch)
  exact (((const 500000).mul (p.of_le (fun v => (gate v).cost))).mul rt).of_le
    (fun v => Machine.cost_andThenLin_le_mul (gate v).M (((IDRequestRoute.route true ch).gate _).M))
attribute [local irreducible] IDMarkedPost.install IDMarkedCoins.stage
private theorem postSize : Poly size (fun v => IDMarkedPost.size (config v.i)) := by
  have n : Poly size (fun v => (config v.i).N) := (const 4).mul ((b.add h).add (const 1))
  have param : Poly size (fun v => (ID.paramsWord v.i.k.p).length) := linear (by intro v;simp only [size,IDNormalizedCost.size,basic];omega)
  have v1 : Poly size (fun v => (v.i.k.I.machine ID.Alg.verify1).cost) := linear (by intro v;simp only [size,IDNormalizedCost.size,basic];omega)
  have v2 : Poly size (fun v => (v.i.k.I.machine ID.Alg.verify2).cost) := linear (by intro v;simp only [size,IDNormalizedCost.size,basic];omega)
  exact (((((n.add r).add h).add param).add v1).add v2)
private theorem wireBound {I J : Type} {z : I → ℕ} {q : J → ℕ} {input : Input J q}
    (f : I → J) (ps : Poly z (fun i => q (f i))) (w : Wire input) :
    Poly z (fun i => (w.gate (f i)).M.cost) := by
  obtain ⟨K,d,F⟩ := w.cost
  exact ((const K).mul ((ps.add (const 1)).pow d)).of_le (fun i => (w.gate (f i)).cost.trans (F (f i)))
private theorem postBound (ch : Fin 4) : Poly size (fun v => (((IDMarkedPost.install ch).gate (config v.i)).M).cost) :=
  @wireBound Job IDMarkedPost.Job size IDMarkedPost.size IDMarkedPost.input
    (fun v => config v.i) postSize (IDMarkedPost.install ch)
private theorem coinBound : Poly size (fun v => (IDMarkedCoins.stage (N0 v.i) v.i.k.h).bound) := by
  simp only [IDMarkedCoins.bound]
  have inner := ((const 2).mul (((const 5).mul (b.add h)).add (const 2))).add (const 1)
  exact (const _).mul (((b.add ((((const 3).mul h).add (const 1)).add inner)).add (const 1)).pow 2)
private theorem joined {ι : Type} (z : ι → ℕ) (f g : ι → Machine) (a : Poly z (fun i => (f i).cost)) (b : Poly z (fun i => (g i).cost)) : Poly z (fun i => ((f i).andThenLin (g i)).cost) :=
  (((const 500000).mul a).mul b).of_le (fun i => Machine.cost_andThenLin_le_mul (f i) (g i))
private theorem pfee (ch : Fin 4) : Poly size (fun v => (P v.i ch).cost) := by
  unfold P
  apply joined size (fun v => (IDMarkedCoins.stage (N0 v.i) v.i.k.h).M) (fun v => ((IDMarkedPost.install ch).gate (config v.i)).M)
  · exact coinBound.of_le (fun v => (IDMarkedCoins.stage (N0 v.i) v.i.k.h).cost)
  · exact postBound ch
attribute [local irreducible] D P
theorem uniform : ∃ K d : ℕ,∀ v : Job,(IDMarkedClient.machine v.i v.A v.vk).cost≤K*(size v+1)^d := by
  let st := fun v : Job => IDCheckedRegisters.store v.vk (IDSessionResume.initial v.i.k.r v.i.k.h [])
  have state := liftBasic IDNormalizedCost.param.1
  have w : Poly size (fun v => (st v).length) := state.of_le fun v =>
    stateFit v.i.k v.vk _ v.key (IDSessionSpace.fresh _ _ _ _ [] (Nat.zero_le _))
  have sum (s : Finset (Fin 4)) : Poly size (fun v => ∑ o ∈ s,((D v.i o).cost+(P v.i o).cost)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=size) 0)
    | insert o s ho ih => simpa only [Finset.sum_insert ho] using (((dfee o).add (pfee o)).add ih)
  have f := sum Finset.univ
  have c : Poly size (fun v => (IDMarkedFamily.ports v.i).carrier.cost) :=
    ((dfee 0).add f).of_le fun v => IDNormalizedCost.carrier_fee (D v.i 0) (D v.i) (P v.i)
  have u : Poly size (fun v => v.i.k.U) := linear (by intro v;simp only [size,IDNormalizedCost.size,basic];omega)
  have l := (((u.add ((const 2).mul h)).add (const 4)).add len)
  have a : Poly size (fun v => v.A.cost) := linear (by intro v;simp only [size,IDNormalizedCost.size,basic];omega)
  let j := fun v : Job => (⟨v.A,IDMarkedFamily.ports v.i,st v,IDNormalizedWrapper.L v.i.k+v.i.lim⟩ : IDWholeCost.Job 4 4)
  have z : Poly size (fun v => IDWholeCost.size (j v)) := by
    dsimp only [IDWholeCost.size,IDWholeCost.fees,j,IDMarkedFamily.ports]
    exact ((((((a.add c).add f).add w).add l).add len).add state)
  obtain ⟨K,d,G⟩ := IDWholeCost.uniform 4 4
  exact ((const K).mul ((z.add (const 1)).pow d)).of_le fun v => G (j v)
end Foundations.IDMarkedCost
