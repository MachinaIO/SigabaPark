import Definitions.Def_Foundations_GeneralLamportRedProcessorCost
import Definitions.Def_Foundations_GeneralLamportRedInvert
import Definitions.Def_Foundations_GeneralLamportRedScheduleCost

/-! Native reductions with a common resource polynomial and linear dependence
on the cost of the signature attacker. -/
namespace Foundations.GeneralLamport.Native.Clocked
open SigabaNeo Cslib MerkleBounds
open RedCoreCost RedProcessorCost

noncomputable def distinguisher (a : Config) (A : Machine 1) :=
  Ports.prf a (RedDistinguish.processor a A)
noncomputable def inverter (a : Config) (A : Machine 1) (j : Position.Idx a) :=
  Ports.ow a (RedInvert.processor a A j)

theorem chain (M S T : Machine) (m s t c : ℕ) (hm : M.cost ≤ m) (hs : S.cost ≤ s*c) (ht : T.cost ≤ t) :
    (M.andThenLin (S.andThenLin T)).cost ≤ (500000*m*(500000*s*t))*c := by
  have h := (Machine.cost_andThenLin_le_mul M (S.andThenLin T)).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 500000 hm) ((Machine.cost_andThenLin_le_mul S T).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hs) ht)))
  exact h.trans_eq (by ring)

theorem uniform : ∃ C d : ℕ,∀ (a : Config) (A : Machine 1),
    (distinguisher a A).cost ≤ C*(a.resources.size+1)^d*A.cost ∧
    ∀ j : Position.Idx a,(inverter a A j).cost ≤ C*(a.resources.size+1)^d*A.cost := by
  obtain ⟨k,e,ports⟩ := Ports.port_bounds
  let b := fun x : Arg => 500000*(RedTable.start x.a).bound*(500000*RedCoreCost.factor x*(RedDistinguish.finish x.a).bound)
  have hb : P b := ((MerkleBounds.const 500000).mul table).mul (((MerkleBounds.const 500000).mul RedCoreCost.uniform).mul finish)
  let g := fun x : Ix => 500000*(RedPlant.machine x.1 x.2).bound*(500000*RedCoreCost.factor (lift x)*(RedOutput.finish x.1 x.2).bound)
  have hg : Q g := ((MerkleBounds.const 500000).mul RedProcessorCost.plant).mul (((MerkleBounds.const 500000).mul (via RedCoreCost.uniform)).mul RedProcessorCost.post)
  obtain ⟨b₀,d,hb₀⟩ := hb
  obtain ⟨g₀,f,hg₀⟩ := hg
  refine ⟨k*(b₀+g₀),e+max d f,fun a A => ?_⟩
  have combine (v l z : ℕ) (hv : v ≤ b₀+g₀) (hl : l ≤ max d f)
      (hz : z ≤ (k*(a.resources.size+1)^e)*(v*(a.resources.size+1)^l*A.cost)) :
      z ≤ k*(b₀+g₀)*(a.resources.size+1)^(e+max d f)*A.cost := by
    rw [pow_add]
    apply hz.trans
    calc _  ≤  (k*(a.resources.size+1)^e)*((b₀+g₀)*(a.resources.size+1)^(max d f)*A.cost) := by gcongr <;> omega
         _ = _ := by ring
  constructor
  · have hc := chain _ _ _ _ _ _ _ (RedTable.start a).cost (RedCoreCost.cost ⟨a,none⟩ A) (RedDistinguish.finish a).cost
    apply combine _ _ _ (Nat.le_add_right b₀ g₀) (Nat.le_max_left d f)
    exact (ports a _).1.trans (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ (hb₀ ⟨a,none⟩))))
  · intro j
    have hc := chain _ _ _ _ _ _ _ (RedPlant.machine a j).cost (RedCoreCost.cost ⟨a,some j⟩ A) (RedOutput.finish a j).cost
    apply combine _ _ _ (Nat.le_add_left g₀ b₀) (Nat.le_max_right d f)
    exact (ports a _).2.trans (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ (hg₀ ⟨a,j⟩))))

end Foundations.GeneralLamport.Native.Clocked
