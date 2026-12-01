import Definitions.Def_Foundations_IDDirectSlotPort
/-! # Uniform cost of the direct attacker's three-channel slot adapter
The only extra inputs to the polynomial are the original clocked machine and
the verifier reply cap. The three request routines share one carrier. -/
namespace Foundations.IDDirectSlotCost
open SigabaNeo IDHostCircuit IDDirectSlotPort MerkleBounds
abbrev Job := Machine 3 × ℕ
def size (v : Job) := v.1.cost+v.2
private theorem dims : Poly size (fun i => cap i.1.time i.2) := by
  have t : Poly size (fun i => i.1.time) := linear (by intro i;unfold size Machine.cost;omega)
  have l : Poly size Prod.snd := linear (by intro i;unfold size;omega)
  exact ((((const 4).mul t).add ((const 2).mul l)).add (const 8))
private theorem wire (w : Wire IDNativeOutput.raw) : Poly size (fun i => (w.gate (cap i.1.time i.2)).M.cost) := by
  obtain ⟨K,d,F⟩ := w.cost
  exact ((const K).mul ((dims.add (const 1)).pow d)).of_le fun i => (w.gate _).cost.trans (F _)
attribute [local irreducible] decision answer
theorem uniform : ∃ K d : ℕ,∀ (A : Machine 3) (L : ℕ),(machine A L).cost≤K*(A.cost+L+1)^d := by
  let p := fun v : Job => ports v.1.time v.2
  have fee (s : Finset (Fin 3)) : Poly size (fun i => ∑ o∈s,(((p i).pre o).cost+((p i).post o).cost)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=size) 0)
    | insert j s hj ih => simpa only [Finset.sum_insert hj,p,ports] using (((wire (decision j)).add (wire answer)).add ih)
  have ff := fee Finset.univ
  have carr : Poly size (fun i => (p i).carrier.cost) :=
    ((const (GlueP.wordMP []).cost).add ff).of_le (fun v => IDNormalizedCost.carrier_fee ..)
  have a : Poly size (fun v => v.1.cost) := linear (by intro i;unfold size;omega)
  have l : Poly size Prod.snd := linear (by intro i;unfold size;omega)
  let job := fun v : Job => (⟨v.1,p v,[],v.2⟩ : IDWholeCost.Job 3 4)
  have all : Poly size (fun i => IDWholeCost.size (job i)) :=
    ((((((a.add carr).add ff).add (const 0)).add l).add l).add (const 0))
  obtain ⟨K,d,F⟩ := IDWholeCost.uniform 3 4
  obtain ⟨B,e,G⟩ := (const K).mul ((all.add (const 1)).pow d)
  exact ⟨B,e,fun A L => (F (job (A,L))).trans (G (A,L))⟩
end Foundations.IDDirectSlotCost
