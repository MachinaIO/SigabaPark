import Definitions.Def_Foundations_SigmaAndABIRuns

/-! Theorem 19.18. One polynomial bounds the complete five-algorithm AND
implementation, including the two header conversions and result assembly. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Foundations.SigmaAndClosedCost
open SigabaNeo Cslib SigmaAndABI RSAHashWires RSAHashStages ShamirRoot MerkleBounds GQCost
open SigmaShares SigmaORView GQTape

structure Input where
  A : Interface
  B : Interface
  p : ℕ
  h : ℕ

def localSize (b : Interface) := b.header.length+b.witness+b.statement+b.commit+b.state+b.response+SigmaProtocol.cost b.impl
def size (i : Input) := localSize i.A+localSize i.B+i.p+i.h
abbrev P := Poly size

theorem each (b : Interface) (a : SigmaProtocol.Alg) : (b.impl.machine a).cost ≤ SigmaProtocol.cost b.impl :=
  Finset.single_le_sum (fun i _ => Nat.zero_le ((b.impl.machine i).time+(b.impl.machine i).descLen)) (Finset.mem_univ a)

theorem Aheader : P (fun i => i.A.header.length) := by
  apply linear;intro i;unfold size localSize;omega

theorem Awitness : P (fun i => i.A.witness) := by
  apply linear;intro i;unfold size localSize;omega

theorem Astatement : P (fun i => i.A.statement) := by
  apply linear;intro i;unfold size localSize;omega

theorem Acommit : P (fun i => i.A.commit) := by
  apply linear;intro i;unfold size localSize;omega

theorem Astate : P (fun i => i.A.state) := by
  apply linear;intro i;unfold size localSize;omega

theorem Aresponse : P (fun i => i.A.response) := by
  apply linear;intro i;unfold size localSize;omega

theorem Acost (j : SigmaProtocol.Alg) : P (fun i => (i.A.impl.machine j).cost) := by
  apply linear;intro i;have := each i.A j;unfold size localSize;omega

theorem Bheader : P (fun i => i.B.header.length) := by
  apply linear;intro i;unfold size localSize;omega

theorem Bwitness : P (fun i => i.B.witness) := by
  apply linear;intro i;unfold size localSize;omega

theorem Bstatement : P (fun i => i.B.statement) := by
  apply linear;intro i;unfold size localSize;omega

theorem Bcommit : P (fun i => i.B.commit) := by
  apply linear;intro i;unfold size localSize;omega

theorem Bstate : P (fun i => i.B.state) := by
  apply linear;intro i;unfold size localSize;omega

theorem Bresponse : P (fun i => i.B.response) := by
  apply linear;intro i;unfold size localSize;omega

theorem Bcost (j : SigmaProtocol.Alg) : P (fun i => (i.B.impl.machine j).cost) := by
  apply linear;intro i;have := each i.B j;unfold size localSize;omega

theorem pLen : P Input.p := by apply linear;intro i;unfold size;omega

theorem hLen : P Input.h := by apply linear;intro i;unfold size;omega

theorem entry (j : SigmaProtocol.Alg) : P (fun i => (route (i.p::(spec i.A i.B i.h j).map Field.size) (both i.A i.B (spec i.A i.B i.h j))).bound) := by
  have hAheader := Aheader
  have hAwitness := Awitness
  have hAstatement := Astatement
  have hAcommit := Acommit
  have hAstate := Astate
  have hAresponse := Aresponse
  have hBheader := Bheader
  have hBwitness := Bwitness
  have hBstatement := Bstatement
  have hBcommit := Bcommit
  have hBstate := Bstate
  have hBresponse := Bresponse
  have hpLen := pLen
  have hhLen := hLen
  apply rt
  all_goals fin_cases j <;> dsimp [spec, Field.size, both,params,Field.read,bytes,tuple,width,firstField,secondField,limbs2,List.zipIdx]
  all_goals try simp only [List.zipIdx,List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Field.part,Field.size,Field.read,limbs2,firstField,secondField,tuple,width,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem lengths (side : Bool) (j : SigmaProtocol.Alg) : P (fun i => inputLen (if side then i.A.header else i.B.header) side (spec i.A i.B i.h j)) := by
  have hAheader := Aheader
  have hAwitness := Awitness
  have hAstatement := Astatement
  have hAcommit := Acommit
  have hAstate := Astate
  have hAresponse := Aresponse
  have hBheader := Bheader
  have hBwitness := Bwitness
  have hBstatement := Bstatement
  have hBcommit := Bcommit
  have hBstate := Bstate
  have hBresponse := Bresponse
  have hpLen := pLen
  have hhLen := hLen
  cases side <;> fin_cases j <;> dsimp [spec,inputLen,Field.part,bytes]
  all_goals try simp only [List.zipIdx,List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Field.part,Field.size,Field.read,limbs2,firstField,secondField,tuple,width,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem join {M N : Input→Stage} (a : P (fun i => (M i).M.cost)) (b : P (fun i => (N i).M.cost)) :
    P (fun i => (ShamirRoot.seq (M i) (N i)).M.cost) :=
  (((MerkleBounds.const 500000).mul a).mul b).of_le (fun i => Machine.cost_andThenLin_le_mul ..)

theorem par (j : SigmaProtocol.Alg) (a b : Input→ℕ) (ha : P a) (hb : P b) :
    P (fun i => (SigmaParallel.parallel (inputLen i.A.header true (spec i.A i.B i.h j))
      (inputLen i.B.header false (spec i.A i.B i.h j)) (a i) (b i) (i.A.impl.machine j) (i.B.impl.machine j)).M.cost) := by
  obtain ⟨C,d,h⟩ := SigmaParallel.uniform
  exact ((MerkleBounds.const C).mul ((((((((lengths true j).add (lengths false j)).add ha).add hb).add (Acost j)).add (Bcost j)).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => h ⟨_,_,_,_,_,_⟩)

theorem pairStage (j : SigmaProtocol.Alg) (a b : Input→ℕ) (ha : P a) (hb : P b) :
    P (fun i => (ShamirRoot.seq (SigmaParallel.parallel (inputLen i.A.header true (spec i.A i.B i.h j))
      (inputLen i.B.header false (spec i.A i.B i.h j)) (2*a i+1) (2*b i+1) (i.A.impl.machine j) (i.B.impl.machine j))
      (route [2*a i+1,2*b i+1] (wrap (a i) (b i)))).M.cost) := by
  apply join (par _ _ _ (((MerkleBounds.const 2).mul ha).add (MerkleBounds.const 1)) (((MerkleBounds.const 2).mul hb).add (MerkleBounds.const 1)))
  apply Poly.of_le _ (fun i => Stage.cost _)
  apply rt
  all_goals simp only [bytes,wrap,tuple,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  all_goals try simp only [List.zipIdx,List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Field.part,Field.size,Field.read,limbs2,firstField,secondField,tuple,width,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
theorem double (j : SigmaProtocol.Alg) (a b : Input→ℕ) (ha : P a) (hb : P b) :
    P (fun i => (SigmaAndHonest.commit (inputLen i.A.header true (spec i.A i.B i.h j)) (inputLen i.B.header false (spec i.A i.B i.h j))
      i.A.commit i.B.commit (a i) (b i) (i.A.impl.machine j) (i.B.impl.machine j)).M.cost) := by
  obtain ⟨K,d,h⟩ := SigmaAndHonest.uniform
  have t := ((((((((lengths true j).add (lengths false j)).add (MerkleBounds.const 0)).add Acommit).add Bcommit).add ha).add hb).add (Acost j)).add (Bcost j)
  exact ((MerkleBounds.const K).mul ((t.add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => h ⟨_,_,0,_,_,_,_,_,_⟩)

theorem last (j : SigmaProtocol.Alg) : P (fun i => (finish i.A i.B i.h j).M.cost) := by
  fin_cases j
  · exact double 0 _ _ Astate Bstate
  · exact pairStage 1 _ _ Aresponse Bresponse
  · exact join (par 2 _ _ (MerkleBounds.const 3) (MerkleBounds.const 3)) (MerkleBounds.const verdict.M.cost)
  · exact pairStage 3 _ _ Awitness Bwitness
  · exact double 4 _ _ Aresponse Bresponse

theorem algorithm (j : SigmaProtocol.Alg) : P (fun i => ((implementation i.A i.B i.p i.h).machine j).cost) :=
  join ((entry j).of_le (fun i => Stage.cost _)) (last j)

theorem uniform : ∃ C d : ℕ, ∀ i : Input, SigmaProtocol.cost (implementation i.A i.B i.p i.h) ≤ C*(size i+1)^d := by
  change P _
  have h := (algorithm 0).add ((algorithm 1).add ((algorithm 2).add ((algorithm 3).add (algorithm 4))))
  apply h.of_le
  intro i
  simp only [SigmaProtocol.cost,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
  rfl
end Foundations.SigmaAndClosedCost
