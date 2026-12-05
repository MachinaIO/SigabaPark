import Definitions.Def_Foundations_BLSAggregatePublicCost
import Definitions.Def_Foundations_BLSAggregateEnvelopeCost
import Definitions.Def_Foundations_BLSAggregatePostCost
/-! Primitive resource bound for the single closed aggregate BLS reduction. -/
namespace Foundations.BLSAggregateTotal
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateHost MerkleBounds
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
def init (Q t L : ℕ) : BLSAggregateSetupCost.Args := ⟨P,Q,t,L⟩
noncomputable def publicArgs (Q t L g : ℕ) : BLSAggregateReplyCost.Args :=
  ⟨init P Q t L,count g+1,packet P Q L g,_,_,R,K⟩
noncomputable def terminalArgs (Q t L g M : ℕ) : BLSAggregateFoldCostBase.Args :=
  ⟨{publicArgs P code K R Q t L g with N:=dict g M},T,g+1,M⟩
noncomputable def resources (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) :=
  A.cost+packet P Q L A.time+read P+cap P Q L A.time+BLSAggregateSetupCost.size (init P Q t L)+
    BLSAggregateReplyCost.size (publicArgs P code K R Q t L A.time)+
    BLSAggregateFoldCostBase.size (terminalArgs P code K R T Q t L A.time M)
noncomputable def arg (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) : BLSAggregateEnvelopeCost.Args :=
  let g := A.time
  let B := packet P Q L g
  ⟨pop,A,B,read P,cap P Q L g,BLSAggregateSetup.machine P pop Q t L,
    (BLSAggregatePost.machine P code K R T pop Q t L (dict g M) (g+1) M B).M,ports P code K R pop Q t L g⟩
theorem sumBound (j : BLSAggregateEnvelopeCost.Args) (x u f k : ℕ)
    (H : j.A.cost+j.B+j.read+j.cap≤x) (U : j.install.cost≤u) (F : j.finish.cost≤f)
    (O : ∀ o,(j.port o).cost≤k) :
    BLSAggregateEnvelopeCost.size j≤x+u+f+3*k := by
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => O o)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have sum' := sum.trans (Nat.mul_le_mul_right _ (BLSClosedAggregate.few j.pop))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add H U) F) sum'
end Foundations.BLSAggregateTotal
