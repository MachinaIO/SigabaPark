import Definitions.Def_Foundations_ThresholdBLSDisclosure

open Foundations
open Foundations.ThresholdBLSDisclosure
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM

theorem Foundations.ThresholdBLSDisclosure.selected_share_view (w : ℕ) (rows : List (Bool × W)) (hw : ∀ r∈rows,r.2.length=w) :
    (machine rows.length w).run (mask rows++data rows)=PMF.pure (disclosed rows) := by
  sorry
