import Definitions.Def_Foundations_FDHRuntimeDriver

open Foundations FDHRuntimeDriver
open SigabaNeo SigabaNeo.Inline Cslib Turing ROM MRoutine GGMRoutine
open Foundations.FDHRuntimeDriver

/-- The closed TDF driver obtains its public input from the initial challenge store and executes both native adaptive ports, returning the result and final store. -/
theorem solution {V : Type} (M : Ports) (A : Machine 2) (U S L : ℕ) (O : Fin 2 × Word → StateT V PMF Word)
    (source enc : V → Word) (Good : V → Prop) (s : V) (ok : Good s)
    (bounded : ∀ v,Good v → (enc v).length≤S)
    (fetch : (source s).length≤U)
    (real : ∀ j (q : Word) v,q.length≤(QFetchU.machine [] U A).time → Good v →
      (M j).run (encodeTuple [q,enc v])=(FDHRuntimeDriver.joint O source (j,q) v).map (fun r => encodeTuple [r.1,enc r.2]))
    (keep : ∀ j (q : Word) v,q.length≤(QFetchU.machine [] U A).time → Good v →
      ∀ r∈(FDHRuntimeDriver.joint O source (j,q) v).support,Good r.2 ∧ r.1.length≤L) :
    (core M A U S L).run (enc s)=(A.runWith O (source s) s).map (fun r => pairOut r.1 (enc r.2)) := by
  exact FDHRuntimeDriver.run M A U S L O source enc Good s ok bounded fetch real keep
