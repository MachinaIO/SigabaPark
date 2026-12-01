import Definitions.Def_Foundations_SigmaQueueWitness
import Definitions.Def_Foundations_SigmaReplayPrices

/-! Retry laws need agree only on occupied jobs of the initial queue.
The one global clock is shared across all sessions. -/
namespace Foundations.SigmaPendingCoupling
open SigabaNeo Cslib SigmaQueueShadow SigmaReplayPrices
theorem couple (j k : ℕ) (draw witness : Word → PMF Bool) (w : Pending) (ws : List Word)
    (holds : Holds j w.1 w.2 ws) (len : j*ws.length≤w.2.length) (fl : ws.length≤w.1.length)
    (law : ∀ r∈ws,draw r=witness r) :
    loop j draw k w=loop j witness k w := by
  induction k generalizing w ws with
  | zero => rfl
  | succ k ih =>
    cases ws with
    | nil =>
      change w.1.headD false=false at holds
      simp only [loop,update,holds,Bool.false_and,Bool.false_eq_true,ite_false,PMF.bind_const]
      exact ih w [] holds len fl law
    | cons a ws =>
      obtain ⟨active,front,tail⟩ := holds
      simp only [loop,front,law a List.mem_cons_self]
      apply congrArg (PMF.bind _)
      funext b
      cases b with
      | false =>
        simp only [update,Bool.and_false,Bool.false_eq_true,ite_false]
        exact ih w (a::ws) ⟨active,front,tail⟩ len fl law
      | true =>
        simp only [update,active,Bool.and_self,ite_true]
        apply ih _ ws
        · apply pad _ _ _ _ tail <;> simp_all [Nat.mul_succ] <;> omega
        · simp_all [Nat.mul_succ];omega
        · simp_all;omega
        · exact fun r h => law r (List.mem_cons_of_mem _ h)
end Foundations.SigmaPendingCoupling
