import Definitions.Def_Foundations_ThresholdGSWordMachine

open Foundations SigabaNeo Cslib SigabaNeo.Tape Foundations.ThresholdGSWordMachine
open ThresholdAdaptiveMachine (Word Kernel layout driver)
open ThresholdAdaptiveExchange (received)
open scoped ENNReal

theorem solution {τ : Type} (A : Machine 2) (N V L B R : ℕ) (P H : PairPrograms)
    (F : Fin 2 → Returned) (init : Fin 2 → Kernel) (host : Fin 2 × Word → StateT τ PMF Word)
    (wfP : ∀ i,(P i).WF) (wfH : ∀ i,(H i).WF)
    (ret : ∀ i w s a,w.length≤(driver A N V).time → s.length≤B →
      (P i).law (received w s a L)=(F i w s (a.take L)).map (fun r => layout w r.1 r.2))
    (loc : ∀ i w s,w.length≤(driver A N V).time → s.length≤B →
      (H i).law (layout w [] s)=(init i w s).map (fun r => layout w r.1 r.2))
    (boundP : ∀ i w s a,w.length≤(driver A N V).time → s.length≤B → a.length≤L →
      ∀ r∈(F i w s a).support,r.1.length≤R ∧ r.2.length≤B)
    (boundH : ∀ i w s,w.length≤(driver A N V).time → s.length≤B →
      ∀ r∈(init i w s).support,r.1.length≤R ∧ r.2.length≤B) (x : Word) (hx : x.length=N) (t : τ)
    (hv : ∀ a∈(oracle host F init L (3,x) ([],t)).support, ∀ r∈(oracle host F init L (2,[]) a.2).support,r.1.length≤V) :
    (machine A N V L B R P H).runWith host x t =
      (((oracle host F init L (3,x) ([],t)).bind fun a => (oracle host F init L (2,[]) a.2).bind fun r =>
        A.runWith (fun q => oracle host F init L (q.1.castSucc.castSucc,q.2)) r.1 r.2).map (fun z => (z.1,z.2.2))) ∧
    (machine A N V L B R P H).cost ≤ HashSignS.factK 4 2 (3^39+1)*
      (sizeBound P H (driver A N V).time L B R)^20*ThresholdAdaptiveCost.driverBound N V*A.cost := by
  exact Foundations.ThresholdGSWordMachine.game A N V L B R P H F init host wfP wfH ret loc boundP boundH x hx t hv
