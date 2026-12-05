import Definitions.Def_Foundations_FSAdaptiveBits

/-! # Uniform full-machine cost for the adaptive computational-HVZK distinguisher
The bound counts the source machine, number of pivot slots, actual guest
input, local packet capacity and three stage machines. Constants precede all
these inputs and are shared by the two transcript worlds. -/
namespace Foundations.FSAdaptiveCost
open SigabaNeo ROM MerkleBounds FSOnePortClient
structure Input where
  K : Parts
  A : Machine 2
  w : Word
  k : ℕ
noncomputable def size (i : Input) := i.A.cost+2^i.k+i.w.length+i.K.room+(i.K.head 0).cost+(i.K.head 1).cost+i.K.tail.cost
theorem uniform : ∃ C d : ℕ,∀ i : Input,(FSAdaptiveBits.adversary i.w i.K i.A i.k).cost≤C*(size i+1)^d := by
  change Poly size _
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;generalize (2:ℕ)^i.k=slots;omega)
  have n : Poly size (fun i => 2^i.k) := linear (by intro i;unfold size;generalize (2:ℕ)^i.k=slots;omega)
  have k : Poly size Input.k := n.of_le (fun i => Nat.lt_two_pow_self.le)
  have l : Poly size (fun i => i.w.length) := linear (by intro i;unfold size;generalize (2:ℕ)^i.k=slots;omega)
  have f : Poly size (fun i => FSDispatchCost.factor i.k) :=
    (((((k.add (const 1)).mul n).add (((const 5).mul n).mul (n.add (const 2)))).add k).add (const 4))
  have dis := (((f.mul (f.add (const 1))).add f).mul a).of_le (fun i => FSDispatchCost.cost i.k 0 i.A)
  let args := fun i : Input => FSOnePortCost.Input.mk i.K (FSRandomDispatch.machine i.k 0 i.A)
  have g (o : Fin 2) : Poly size (fun i => (i.K.head o).cost) := by
    fin_cases o
    · change Poly size (fun i => (i.K.head 0).cost);exact linear (by intro i;unfold size;generalize (2:ℕ)^i.k=slots;omega)
    · change Poly size (fun i => (i.K.head 1).cost);exact linear (by intro i;unfold size;generalize (2:ℕ)^i.k=slots;omega)
  have v : Poly size (fun i => i.K.tail.cost) := linear (by intro i;unfold size;generalize (2:ℕ)^i.k=slots;omega)
  have room : Poly size (fun i => i.K.room) := linear (by intro i;unfold size;generalize (2:ℕ)^i.k=slots;omega)
  have ss : Poly size (fun i => FSOnePortCost.size (args i)) := ((((dis.add room).add (g 0)).add (g 1)).add v)
  obtain ⟨C,d,hc⟩ := FSOnePortCost.uniform
  have client := ((const C).mul ((ss.add (const 1)).pow d)).of_le (fun i => hc (args i))
  exact (((l.add (const 2)).mul (l.add (const 3))).mul client).of_le (fun i => FSGuestInput.cost i.w _)
end Foundations.FSAdaptiveCost
