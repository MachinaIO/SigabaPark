import Definitions.Def_Foundations_SigmaAndABIRuns

/-! # Uniform cost of the five-algorithm AND interface
The size counts each component implementation once, both headers and all
field widths. The same constants apply to every input protocol. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
namespace Foundations.SigmaAndCost
open SigabaNeo SigabaNeo.Tape ShamirRoot RSAHashStages RSAHashWires MerkleBounds GQCost
open SigmaAndABI SigmaShares
structure Inputs where
  A : Interface
  B : Interface
  p : ℕ
  h : ℕ
def dim (A : Interface) := A.header.length+A.witness+A.statement+A.commit+A.state+A.response
def size (i : Inputs) := dim i.A+dim i.B+i.p+i.h+SigmaProtocol.cost i.A.impl+SigmaProtocol.cost i.B.impl
abbrev P := Poly size
theorem component (I : Impl SigmaProtocol.sig) (a : SigmaProtocol.Alg) : (I.machine a).cost≤SigmaProtocol.cost I :=
  Finset.single_le_sum (f:=fun i => (I.machine i).cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

theorem seqM {a b : Inputs → Stage} (ha : P (fun i => (a i).M.cost)) (hb : P (fun i => (b i).M.cost)) :
    P (fun i => (seq (a i) (b i)).M.cost) :=
  (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
theorem router (ks : Inputs → List ℕ) (e : Inputs → Expr) (n : P (fun i => bytes (ks i)))
    (w : P (fun i => width (bytes (ks i)) (ks i) (e i))) : P (fun i => (route (ks i) (e i)).M.cost) :=
  (rt _ _ n w).of_le (fun _ => Stage.cost _)
theorem parallel {l r t s : Inputs → ℕ} (hl : P l) (hr : P r) (ht : P t) (hs : P s) (a : SigmaProtocol.Alg) :
    P (fun i => (SigmaParallel.parallel (l i) (r i) (t i) (s i) (i.A.impl.machine a) (i.B.impl.machine a)).M.cost) := by
  obtain ⟨K,d,H⟩ := SigmaParallel.uniform
  have A : P (fun i => (i.A.impl.machine a).cost) := linear fun i => (component ..).trans (by unfold size;omega)
  have B : P (fun i => (i.B.impl.machine a).cost) := linear fun i => (component ..).trans (by unfold size;omega)
  exact ((MerkleBounds.const K).mul (((((((hl.add hr).add ht).add hs).add A).add B).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => H ⟨l i,r i,t i,s i,_,_⟩)
theorem commit {l r t s u v : Inputs → ℕ} (hl : P l) (hr : P r) (ht : P t) (hs : P s) (hu : P u) (hv : P v)
    (a : SigmaProtocol.Alg) : P (fun i => (SigmaAndHonest.commit (l i) (r i) (t i) (s i) (u i) (v i) (i.A.impl.machine a) (i.B.impl.machine a)).M.cost) := by
  obtain ⟨K,d,H⟩ := SigmaAndHonest.uniform
  have A : P (fun i => (i.A.impl.machine a).cost) := linear fun i => (component ..).trans (by unfold size;omega)
  have B : P (fun i => (i.B.impl.machine a).cost) := linear fun i => (component ..).trans (by unfold size;omega)
  exact ((MerkleBounds.const K).mul ((((((((((hl.add hr).add (MerkleBounds.const 0)).add ht).add hs).add hu).add hv).add A).add B).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => H ⟨l i,r i,0,t i,s i,u i,v i,_,_⟩)

private theorem spec0 (A B : Interface) (h : ℕ) : spec A B h ⟨0,by decide⟩=[.paired A.witness B.witness,.paired A.statement B.statement] := rfl
private theorem spec1 (A B : Interface) (h : ℕ) : spec A B h ⟨1,by decide⟩=[.paired A.witness B.witness,.paired A.statement B.statement,.paired A.state B.state,.shared h] := rfl
private theorem spec2 (A B : Interface) (h : ℕ) : spec A B h ⟨2,by decide⟩=[.paired A.statement B.statement,.paired A.commit B.commit,.shared h,.paired A.response B.response] := rfl
private theorem spec3 (A B : Interface) (h : ℕ) : spec A B h ⟨3,by decide⟩=[.paired A.statement B.statement,.paired A.commit B.commit,.shared h,.paired A.response B.response,.shared h,.paired A.response B.response] := rfl
private theorem spec4 (A B : Interface) (h : ℕ) : spec A B h ⟨4,by decide⟩=[.paired A.statement B.statement,.shared h] := rfl

local macro "field_poly" : tactic => `(tactic|
  ((try simp only [spec0,spec1,spec2,spec3,spec4,inputLen,bytes,Field.size,Field.part,Field.read,params,both,firstField,secondField,wrap,tuple,width,
      List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,limbs2,ite_true,ite_false,Bool.false_eq_true,
      Prod.fst,Prod.snd,Nat.zero_add,Nat.reduceAdd]) <;>
   with_reducible repeat' first | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul |
      (apply linear;intro i;simp only [size,dim];omega)))
theorem per (a : SigmaProtocol.Alg) : P (fun i => ((implementation i.A i.B i.p i.h).machine a).cost) := by
  change P (fun i => (call i.A i.B i.p i.h a).M.cost)
  unfold call
  apply seqM
  · fin_cases a <;> apply router <;> field_poly
  · fin_cases a
    · apply commit <;> field_poly
    · apply seqM
      · apply parallel <;> field_poly
      · apply router <;> field_poly
    · apply seqM
      · apply parallel <;> field_poly
      · exact MerkleBounds.const _
    · apply seqM
      · apply parallel <;> field_poly
      · apply router <;> field_poly
    · apply commit <;> field_poly

theorem uniform : ∃ K d : ℕ,∀ i : Inputs,SigmaProtocol.cost (implementation i.A i.B i.p i.h)≤K*(size i+1)^d := by
  have all := ((((per 0).add (per 1)).add (per 2)).add (per 3)).add (per 4)
  apply all.of_le
  intro i
  unfold SigmaProtocol.cost
  rw [Fin.sum_univ_five]
  change _≤_
  simp only [Machine.cost,add_assoc]
  rfl
end Foundations.SigmaAndCost
