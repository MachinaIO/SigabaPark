import Definitions.Def_Foundations_SealedTagTrialSemantic

open Foundations
open SigabaNeo Cslib Turing Probability.PMF
open SealedTagOneSignature (History W record wire signed candidate localOracle)
open Foundations.SealedTagTrialSemantic

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (A : Machine 1) (x : W) :
    (SealedTagTrialDriver.machine p A (I.machine MAC.Alg.sign).time v n t j).runWith (MAC.signOracle p I k) x [] =
      (A.runWith (localOracle p I k v n t j true) x []).map (fun z => (candidate n t z.1 z.2,signed z.2)) := by
  exact SealedTagTrialSemantic.faithful p I k v n t j A x
