import Definitions.Def_Foundations_ThresholdBLSShamirShape

namespace Foundations.ThresholdBLSShamirShape
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSelection
open ThresholdBLSShamirDomain Cslib.Crypto.Protocols.SecretSharing

theorem selected_shamir_denial (P : Certified.Params) (c : Choice) (hd : c.d<c.n) (hn : c.n<P.val.q) (small : c.coalition.card≤c.d) :
    ¬ThresholdSpanSharing.accepts (matrix P c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition) := by
  sorry
end Foundations.ThresholdBLSShamirShape
