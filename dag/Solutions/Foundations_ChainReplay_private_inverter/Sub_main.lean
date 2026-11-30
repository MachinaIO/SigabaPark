import Definitions.Def_Foundations_ChainReplay

open Foundations SigabaNeo

theorem solution (M : Machine) (A : Machine 1) (H : (List Bool) → (List Bool)) (w n q : ℕ)
    (key : (List Bool)) (hk : key.length=w) (hq : q≤n)
    (len : ∀ x : (List Bool),x.length=w → (H x).length=w)
    (hash : ∀ x : (List Bool),x.length=w → M.run x=PMF.pure (H x)) :
    (ChainReplay.inverter M A w q).cost ≤ ChainReplay.factor w q*M.cost^6*A.cost ∧
    let f := ChainReplay.current H n key
    (ChainReplay.inverter M A w q).run (f q) =
      (A.runWith ChainReplay.pop (f 0) (some (ChainReplay.transcript f 0 q))).map
        (fun z => (SigabaNeo.Inline.pairOut z.1 (StreamSessions.enc z.2)).take w) := by
  exact ⟨ChainReplay.cost ..,ChainReplay.inverter_law M A H w n q key hk hq len hash⟩
