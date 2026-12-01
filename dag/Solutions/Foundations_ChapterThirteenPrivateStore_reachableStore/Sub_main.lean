import Definitions.Def_Foundations_ChapterThirteenPrivateStore

open Foundations ChapterThirteenPrivateStore
open SigabaNeo SigabaNeo.Inline Cslib ROM SigncryptionAEPorts
open Foundations.ChapterThirteenPrivateStore

/-- A mixed-oracle client forwards live calls and simulates private calls on an encoded reachable store, preserving its joint output and external state. -/
theorem solution {n k : ℕ} {V U : Type} (route : Fin n → Option (Fin k)) (M : Fin n → Machine)
    (F : Fin n → Word → V → PMF (Word × V)) (O : Fin k × Word → StateT U PMF Word)
    (enc : V → Word) (Good : V → Prop) (S L : ℕ) (A : Machine n) (input : Word) (v : V) (u : U)
    (init : Good v) (size : ∀ s,Good s → (enc s).length≤S)
    (outer : ∀ q t r,r∈(O q t).support → r.1.length≤L)
    (step : ∀ j q s,q.length≤A.time → Good s → route j=none →
      (M j).run (encodeTuple [enc s,q])=(F j q s).map (fun r => encodeTuple [r.1,enc r.2]))
    (keep : ∀ j (q : Word) s,q.length≤A.time → Good s → ∀ r∈(F j q s).support,Good r.2 ∧ r.1.length≤L) :
    (DHROMDecisionAdversary.machine route M S L A (enc v)).runWith O input u =
      (A.runWith (host route F O) input (v,u)).map (fun z => (z.1,z.2.2)) := by
  exact ChapterThirteenPrivateStore.run route M F O enc Good S L A input v u init size outer step keep
