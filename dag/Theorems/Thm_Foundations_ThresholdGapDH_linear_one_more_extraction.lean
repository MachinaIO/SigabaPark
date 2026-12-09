import Definitions.Def_Foundations_ThresholdGapDH

open Foundations
open Foundations.ThresholdGapDH
open ThresholdGapSpan ThresholdFeldmanSharing ThresholdElGamalFull
variable {q t : ℕ} [Fact q.Prime] {M G : Type} [Fintype M] [DecidableEq M] [CommGroup G]
open Foundations.ThresholdGapDH

theorem Foundations.ThresholdGapDH.linear_one_more_extraction (g : G) (hg : g^q=1) (μ : Fin t → ZMod q) (ν : M → ZMod q) (m : M)
    (log : List (M × ZMod q)) (L : Finset (ZMod q)) (hz : 0∉L) (ht : L.card<t)
    (hlog : ∀ x, (m,x)∈log → x∈L) (z : G) (good : z=power (power g (ν m)) (share μ 0)) :
    wins g μ ν (log.map (fun s => row s.1 s.2)) (row m 0) z := by
  sorry
