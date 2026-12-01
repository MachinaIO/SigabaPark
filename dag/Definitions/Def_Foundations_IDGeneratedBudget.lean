import Definitions.Def_Foundations_IDGeneratedMarkedCost
import Definitions.Def_Foundations_IDGeneratedNominationCost

/-! # Uniform costs in the data of the ordinary identification game
The polynomial charges native prover, verifier and key generation machines.
The transcript capacity is derived from their clocks. No generated key,
transcript, adversary tape or slot index occurs in the size parameter. -/
namespace Foundations.IDGeneratedBudget
open SigabaNeo MerkleBounds
structure Job where
  p : ID.Params
  I : Impl ID.sig
  A : Machine 4
  r : ℕ
  h : ℕ
def size (v : Job) := v.A.cost+v.r+v.h+(ID.paramsWord v.p).length+
  (v.I.machine ID.Alg.gen).cost+(v.I.machine ID.Alg.prove1).cost+
  (v.I.machine ID.Alg.verify1).cost+(v.I.machine ID.Alg.prove2).cost+
  (v.I.machine ID.Alg.verify2).cost
noncomputable def cfg (v : Job) := IDGeneratedSessions.config v.p v.I v.r v.h v.A
noncomputable def normal (v : Job) : IDNormalizedCost.Job := ⟨cfg v,v.A,[],[],Nat.zero_le _,Nat.zero_le _⟩
private theorem clocks : Poly size (fun i => IDHonestReply.limit i.I) := by
  have a : Poly size (fun v => (v.I.machine ID.Alg.prove1).time) := linear (by intro v;unfold size Machine.cost;omega)
  have b : Poly size (fun v => (v.I.machine ID.Alg.verify1).time) := linear (by intro v;unfold size Machine.cost;omega)
  have c : Poly size (fun v => (v.I.machine ID.Alg.prove2).time) := linear (by intro v;unfold size Machine.cost;omega)
  exact ((const 2).mul ((a.add b).add c)).add (const 5)
theorem normalized : Poly size (fun v => IDNormalizedCost.size (normal v)) := by
  have a : Poly size (fun v => v.A.cost) := linear (by intro v;unfold size;omega)
  have t := a.of_le (f:=fun v => v.A.time) (fun v => Nat.le_add_right ..)
  have u := t.mul (((const 2).mul clocks).add (const 1))
  have tail : Poly size (fun v => v.h+v.r+(v.I.machine ID.Alg.gen).time+
    (ID.paramsWord v.p).length+(v.I.machine ID.Alg.verify1).cost+(v.I.machine ID.Alg.verify2).cost) :=
    linear (by intro v;unfold size Machine.cost;omega)
  exact ((((a.add t).add u).add tail)).of_le (by intro v;simp only [IDNormalizedCost.size,normal,cfg,IDGeneratedSessions.config];omega)
theorem marked : ∃ K d : ℕ,∀ (v : Job) (j : Fin v.r),
    (IDGeneratedMarked.machine ⟨cfg v,j,IDHonestReply.limit v.I⟩ v.A).cost≤K*(size v+1)^d := by
  obtain ⟨B,e,G⟩ := IDGeneratedMarkedCost.uniform
  obtain ⟨K,d,F⟩ := (const B).mul (((normalized.add clocks).add (const 1)).pow e)
  refine ⟨K,d,fun v j => ?_⟩
  exact (G ⟨⟨cfg v,j,IDHonestReply.limit v.I⟩,v.A,[],Nat.zero_le _⟩).trans (F v)
theorem nomination : ∃ K d : ℕ,∀ (v : Job) (M : Machine),
    (IDPublicNomination.machine (cfg v) v.A M).cost≤K*(size v+M.cost+1)^d := by
  let z := fun i : Job × Machine => size i.1+i.2.cost
  obtain ⟨B,e,G⟩ := normalized
  have base : Poly z (fun i => IDNormalizedCost.size (normal i.1)) :=
    ⟨B,e,fun i => (G i.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold z;omega) _))⟩
  have m : Poly z (fun i => i.2.cost) := linear (by intro v;unfold z;omega)
  obtain ⟨C,f,H⟩ := IDGeneratedNominationCost.uniform
  obtain ⟨K,d,F⟩ := (const C).mul (((base.add m).add (const 1)).pow f)
  exact ⟨K,d,fun v M => (H (normal v,M)).trans (F (v,M))⟩
end Foundations.IDGeneratedBudget
