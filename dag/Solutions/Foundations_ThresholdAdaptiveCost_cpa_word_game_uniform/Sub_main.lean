import Definitions.Def_Foundations_ThresholdAdaptiveCost

open Foundations SigabaNeo Cslib SigabaNeo.Tape ThresholdAdaptiveMachine Foundations.ThresholdAdaptiveCost
open scoped ENNReal

theorem solution {τ : Type} (A : Machine 2) (N V L B : ℕ) (P : Programs) (F : Fin 3 → Kernel)
    (host : Fin 1 × Word → StateT τ PMF Word) (hp : ∀ i,(P i).WF)
    (localLaw : ∀ i w s, w.length≤(driver A N V).time → s.length≤B →
      (P i).law (layout w [] s) = (F i w s).map (fun r => layout w r.1 r.2))
    (bounded : ∀ i w s, w.length≤(driver A N V).time → s.length≤B →
      ∀ r∈(F i w s).support,r.1.length≤L ∧ r.2.length≤B) (x : Word) (hx : x.length=N) (t : τ)
    (hv : ∀ a∈(oracle host F L (3,x) ([],t)).support, ∀ r∈(oracle host F L (2,[]) a.2).support,r.1.length≤V) :
    (machine A N V L B P).runWith host x t =
      (((oracle host F L (3,x) ([],t)).bind fun a => (oracle host F L (2,[]) a.2).bind fun r =>
        A.runWith (fun q => oracle host F L (q.1.castSucc.castSucc,q.2)) r.1 r.2).map (fun z => (z.1,z.2.2))) ∧
    (machine A N V L B P).cost ≤ HashSignS.factK 4 1 (3^39+1)*
      (units P (driver A N V).time L B)^20*driverBound N V*A.cost := by
  exact Foundations.ThresholdAdaptiveCost.game A N V L B P F host hp localLaw bounded x hx t hv
