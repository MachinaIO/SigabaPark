import Definitions.Def_Foundations_IDBudgetPoly
import Definitions.Def_Foundations_IDPublicWitness
import Definitions.Def_Foundations_IDGeneratedBudget
/-! # Cost of extracting from a generated public key
Both complete passes, each initialization, and the final Sigma extractor
are charged to one polynomial in original machines, widths and parameters. -/
namespace Foundations.IDWitnessBudget
open SigabaNeo IDBudgetPoly SigmaProtocol
structure Job where
  R : Relation
  p : Params
  J : Impl sig
  d : ID.Params
  I : Impl ID.sig
  A : Machine 4
  r : ℕ
  M : Machine
def base (v : Job) : IDGeneratedBudget.Job := ⟨v.d,v.I,v.A,v.r,v.p.chalLen⟩
noncomputable def size (v : Job) := IDGeneratedBudget.size (base v)+v.M.cost+
  (paramsWord v.R v.p).length+(v.J.machine Alg.extract).cost
noncomputable def hdr (v : Job) : IDPublicWitness.Header :=
  ⟨ID.paramsWord v.d,paramsWord v.R v.p,(v.I.machine ID.Alg.gen).time⟩
theorem uniform : ∃ K d : ℕ,∀ v : Job,(IDPublicWitness.build v.r v.R v.p v.J v.d v.I v.A v.M).cost≤K*(size v+1)^d := by
  let z : Job → ℕ := size
  have core : Poly z (fun (v : Job) => IDGeneratedBudget.size (base v)+v.M.cost) := by apply linear;intro v;unfold z size;omega
  obtain ⟨C,f,F⟩ := IDGeneratedBudget.nomination
  have nom := ((const C).mul ((core.add (const 1)).pow f)).of_le (fun (v : Job) => F (base v) v.M)
  have idw : Poly z (fun (v : Job) => (hdr v).id.length) := by apply linear;intro v;simp only [z,size,hdr,base,IDGeneratedBudget.size];omega
  have sw : Poly z (fun (v : Job) => (hdr v).sigma.length) := by apply linear;intro v;simp only [z,size,hdr];omega
  have kw : Poly z (fun (v : Job) => (hdr v).width) := by apply linear;intro v;simp only [z,size,hdr,base,IDGeneratedBudget.size,Machine.cost];omega
  have cap : Poly z (fun (v : Job) => IDPublicWitness.limit (hdr v)) := (((((const 4).mul idw).add ((const 6).mul kw)).add ((const 2).mul sw)).add (const 7))
  obtain ⟨B,e,G⟩ := IDPublicWitness.header.cost
  have H : Poly z (fun (v : Job) => (IDPublicWitness.header.gate (hdr v)).M.cost) :=
    ((const B).mul ((((idw.add sw).add kw).add (const 1)).pow e)).of_le (fun (v : Job) => (IDPublicWitness.header.gate (hdr v)).cost.trans (G _))
  have r : Poly z Job.r := by apply linear;intro v;simp only [z,size,base,IDGeneratedBudget.size];omega
  have h : Poly z (fun (v : Job) => v.p.chalLen) := by apply linear;intro v;simp only [z,size,base,IDGeneratedBudget.size];omega
  have E : Poly z (fun (v : Job) => (v.J.machine Alg.extract).cost) := by apply linear;intro v;unfold z size;omega
  obtain ⟨Q,a,L⟩ := IDHostWitness.uniform
  have run := ((const Q).mul ((((((nom.add r).add h).add cap).add E).add (const 1)).pow a)).of_le
    (fun (v : Job) => L _ v.r v.p.chalLen (IDPublicWitness.limit (hdr v)) v.J)
  exact (((const 500000).mul H).mul run).of_le (fun (v : Job) => Machine.cost_andThenLin_le_mul ..)
end Foundations.IDWitnessBudget
