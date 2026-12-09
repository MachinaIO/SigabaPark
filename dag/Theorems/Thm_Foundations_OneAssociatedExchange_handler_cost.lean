import Definitions.Def_Foundations_OneAssociatedExchange

open Foundations SigabaNeo Cslib Foundations.OneAssociatedExchange

theorem Foundations.OneAssociatedExchange.handler_cost (M : Machine) (T lim : ℕ) :
    let n := N M lim
    let c := steps M T lim
    let b := B M T n
    Fintype.card (handler M T lim).State ≤ 2*T+83+180*c+20*M.cost^2 ∧
    (handler M T lim).time ≤ 3*T+30+7*n+4*(c*(2*(b+c)+5))+30*M.cost^2 := by
  sorry
