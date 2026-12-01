import Definitions.Def_Foundations_SigncryptionAEPorts

open Foundations SigncryptionAEPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM MRoutine EtMR ElGamalM
open GGMHM GlueP NonceRouteWorkspace ROM FDHImageProcessor

/-- The compiled ROM-hybrid adversary interleaves local stateful and external protected channels with the exact transcript of the mixed client. -/
theorem solution {n k : ℕ} {U : Type} (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (D : Step n)
    (O : Fin k × Word → StateT U PMF Word) (S L : ℕ) (A : Machine n) (input initial outer : Word) (u : U)
    (hi : initial.length≤S) (real : Realizes route M D A.time S) (bounded : Bound D A.time S L)
    (capO : ∀ q v,∀ r∈(O q v).support,r.1.length≤L) :
    (machine route M S L A input initial).runWith O outer u =
    (A.runWith (joint route D O) input (initial,u)).map (fun z => (z.1,z.2.2)) := by
  exact SigncryptionAEPorts.run route M D O S L A input initial outer u hi real bounded capO
