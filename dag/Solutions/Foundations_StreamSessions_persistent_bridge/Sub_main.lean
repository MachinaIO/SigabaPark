import Definitions.Def_Foundations_StreamSessions

open Foundations SigabaNeo

theorem solution (m L : ℕ) (A : Machine 2) (p : List Bool) :
    (StreamSessions.compiled m L A p).cost ≤ StreamSessions.factor m L A p * A.cost ∧
    ∀ xs : List (List Bool), StreamSessions.ok m L (some xs) →
    (StreamSessions.compiled m L A p).run (StreamSessions.enc (some xs)) =
      (A.runWith StreamSessions.oracle p (some xs)).map
        (fun z => SigabaNeo.Inline.pairOut z.1 (StreamSessions.enc z.2)) := by
  exact ⟨StreamSessions.cost ..,fun xs h => StreamSessions.bridge m L A p xs h⟩
