import Definitions.Def_Foundations_Yao_PrepRow

/-! Uniform tape-program bounds for a physical hybrid job and an input token. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Foundations.Yao.PrepRowCost
open SigabaNeo PrepWriter PrepRow

def budget (pw : Word) (κ ι g : ℕ) := 100000*(pw.length+κ+ι+(8*g)*(κ+1)+1)

theorem index_bound (ι g κ : ℕ) (z : Word) : index ι g z*(κ+1) ≤ (8*g)*(κ+1) :=
  Nat.mul_le_mul_right _ ((List.idxOf_le_length ..).trans_eq (HostBatch.points_length ..))

theorem row_bound (pw : Word) (κ ι g t : ℕ) (a b : Bool) :
    (framed (PrepRow.row pw κ ι g t a b)).bound ≤ budget pw κ ι g := by
  have hl := index_bound ι g κ (pt ι t a b false)
  have hr := index_bound ι g κ (pt ι t a b true)
  cases a <;> cases b <;>
    simp only [PrepRow.row,tuple,framed,cat,lit,semantic,key,over,inactive,token,eitherF,dropped,atBit,parity,
      invert,both,test,slice,Bool.false_eq_true,ite_false,ite_true,length_pt,length_zerosW,List.length_cons,List.length_nil,budget] at * <;> omega

theorem token_bound (r : Fin 40) (κ : ℕ) :
    (framed (token r κ (atBit r 4))).bound ≤ 1000*(κ+1) := by
  simp only [framed,token,key,atBit,cat,lit,parity,test,slice,List.length_cons,List.length_nil];omega

end Foundations.Yao.PrepRowCost
