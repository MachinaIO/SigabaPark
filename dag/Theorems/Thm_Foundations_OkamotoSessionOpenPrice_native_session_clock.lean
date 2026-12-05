import Definitions.Def_Foundations_OkamotoSessionOpenPrice

namespace Foundations.OkamotoSessionOpenPrice
open SigabaNeo ShamirRoot MerkleBounds SigmaOrRawIndex SigmaOrRawClockRules
open OkamotoSessionPrice (Args size)

theorem native_session_clock : ∃ K d : ℕ,∀ i : OkamotoSessionPrice.Args,
    (OkamotoSessionOpen.machine i.P i.t i.cap (OkamotoSessionRetire.args i.N i.T)).cost +
      (OkamotoSessionRetire.handler i.P i.p i.N i.T i.cap).M.cost ≤K*(OkamotoSessionPrice.size i+1)^d := by
  apply Foundations.OkamotoSessionOpenPrice.uniform <;> assumption

end Foundations.OkamotoSessionOpenPrice
