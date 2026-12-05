import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_ThresholdAdaptiveMachine

/-! The accountable client installs the challenge, fetches its public view and submits its raw candidate on a final port. -/
namespace Foundations.ThresholdBLSAccountDriver
open SigabaNeo Cslib Turing
abbrev W := List Bool

noncomputable def machine (A : Machine 2) (key view reply : ℕ) : Machine 5 :=
  InSubmit.submit (QFetchU.machine [] view (OutQ.outQuery (ThresholdOracleClock.machine A) reply)) key

theorem run {σ : Type} (A : Machine 2) (key view reply : ℕ)
    (O : Fin 5 × W → StateT σ PMF W) (x : W) (len : x.length=key) (s : σ)
    (hview : ∀ a∈(O (4,x) s).support,∀ v∈(O (3,[]) a.2).support,v.1.length≤view)
    (hend : ∀ b st,∀ r∈(O (2,b) st).support,r.1.length≤reply) :
    (machine A key view reply).runWith O x s=(O (4,x) s).bind fun a =>
      (O (3,[]) a.2).bind fun v =>
      (A.runWith (fun z => O (z.1.castSucc.castSucc.castSucc,z.2)) v.1 v.2).bind fun o =>
        O (2,o.1) o.2 := by
  rw [machine,InSubmit.runWith_submit _ _ _ _ len]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  rw [QFetchU.machine_law _ _ _ _ _ (hview a ha)]
  apply congrArg (PMF.bind _)
  funext v
  rw [OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts A _ _ _) hend,ThresholdOracleClock.law]
  rfl

theorem cost (A : Machine 2) (key view reply : ℕ) :
    (machine A key view reply).cost≤(2*key+39)*
      ((2+3*(view+3)*(7+(view+3)))*((reply+29)*(2*(A.time+2)^2*A.cost))) := by
  apply (InSubmit.cost_submit_le ..).trans
  apply Nat.mul_le_mul_left
  apply (QFetchU.machine_cost ..).trans
  simp only [QFetchU.factor,List.length_nil,Nat.zero_add]
  apply Nat.mul_le_mul_left
  apply (OutQ.cost_outQuery_le ..).trans
  exact Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A)

end Foundations.ThresholdBLSAccountDriver
