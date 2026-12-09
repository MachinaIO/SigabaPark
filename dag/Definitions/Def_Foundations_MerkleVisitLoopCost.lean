import Definitions.Def_Foundations_MerkleVisitLoopRun
/-! # Uniform cost of the complete Merkle path-assignment machine
The description and clock count a fixed register program per path index.
Neither the cached keys, the number of possible histories, nor the planted
public key enters the machine description. -/
namespace Foundations.MerkleVisitLoopCost
open SigabaNeo CSM TDFExchange MerkleVisitLoop MerkleVisitLoopRun
theorem weight (B d : ℕ) : (MerkleVisitLoop.loop B d).block.weight≤200*d+20 := by
  have a : (one B).block.weight≤200 := by change (one 0).block.weight≤200;decide
  induction d with
  | zero => change 15≤20;decide
  | succ d ih =>
    change (one B).block.weight+(MerkleVisitLoop.loop B d).block.weight≤_
    omega

theorem cost : ∃ C : ℕ,0<C ∧ ∀ B g d : ℕ,
    (machine B g d).cost≤C*((B+1)*(d+1))^4 := by
  refine ⟨40018*10000^4+1038*3^42*2000000^2,by positivity,?_⟩
  intro B g d
  let r:=((MerkleVisitLoop.init B g).seq (MerkleVisitLoop.loop B d)).block
  let H:=(B+1)*(d+1)
  have a : (MerkleVisitLoop.init B g).block.weight≤80 := by change 49≤80;decide
  have h:=weight B d
  have ww : r.weight≤200*(d+1) := by
    change (MerkleVisitLoop.init B g).block.weight+(MerkleVisitLoop.loop B d).block.weight≤_;omega
  have prod : r.weight*(cap B+1)≤6600*H := calc
    _ ≤ (200*(d+1))*(33*(B+1)) := Nat.mul_le_mul ww (by unfold cap;omega)
    _ = _ := by dsimp [H];ring
  have one : 0<H := by dsimp [H];positivity
  have bh : B+1≤H := by dsimp [H];nlinarith [Nat.zero_le (B*d)]
  unfold cap at prod
  have bound:=mach_cost_leX r.shape (by decide) (cap B) (10000*H) (2000000*H)
    (by unfold cap;omega) (by unfold cap;omega)
  change (machine B g d).cost≤_ at bound
  calc _ ≤ _ := bound
       _ = 40018*10000^4*H^4+1038*3^42*2000000^2*H^2 := by ring
       _ ≤ 40018*10000^4*H^4+1038*3^42*2000000^2*H^4 := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right one (show 2≤4 by decide))) _
       _ = _ := by dsimp [H];ring
end Foundations.MerkleVisitLoopCost
