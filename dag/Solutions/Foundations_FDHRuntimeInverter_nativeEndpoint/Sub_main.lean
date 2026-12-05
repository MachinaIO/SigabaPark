import Definitions.Def_Foundations_FDHRuntimeInverter

open Foundations FDHRuntimeInverter
open SigabaNeo SigabaNeo.Inline Cslib ROM FDHRuntimeDriver
open Foundations.FDHRuntimeInverter

/-- The closed dynamic-inversion wrapper reads its challenge input, executes its initialized native ports and returns the validated signature component of the original client output. -/
theorem solution {V : Type} (init : Machine) (M : Ports) (A : Machine 2) (U S L : ℕ)
    (O : Fin 2 × Word → StateT V PMF Word) (source enc : V → Word) (Good : V → Prop)
    (s : V) (input : Word) (install : init.run input=PMF.pure (enc s)) (ok : Good s)
    (bounded : ∀ v,Good v → (enc v).length≤S) (fetch : (source s).length≤U)
    (real : ∀ j (q : Word) v,q.length≤(QFetchU.machine [] U A).time → Good v →
      (M j).run (encodeTuple [q,enc v])=(joint O source (j,q) v).map (fun r => encodeTuple [r.1,enc r.2]))
    (keep : ∀ j (q : Word) v,q.length≤(QFetchU.machine [] U A).time → Good v →
      ∀ r∈(joint O source (j,q) v).support,Good r.2 ∧ r.1.length≤L) :
    (FDHRuntimeInverter.machine init M A U S L).run input=(A.runWith O (source s) s).map (fun r => FDHDynamicExtraction.candidate r.1) := by
  exact FDHRuntimeInverter.run init M A U S L O source enc Good s input install ok bounded fetch real keep
