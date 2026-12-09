import Definitions.Def_Foundations_DHROMDecisionAdversary

open Foundations DHROMDecisionAdversary
open SigabaNeo SigabaNeo.Inline Cslib ROM DLog DHSigncryptionROM SigncryptionAEPorts CSM MRoutine

/-- The compiled interactive DH adversary passes the runtime public challenge to its native client and sends adaptive requests to the challenger decision ports while preserving local state. -/
theorem solution {n k : ℕ} (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (route : Fin n → Option (Fin k))
    (M : Fin n → Machine) (D : Step n) (S L : ℕ) (A : Machine n) (init : Word)
    (hi : init.length≤S) (hl : 1≤L) (real : Realizes route M D A.time S) (bounded : Bound D A.time S L) :
    challenge G e (DHROMDecisionAdversary.machine route M S L A init) =
      G.expLaw.bind fun a => G.expLaw.bind fun b =>
        (A.runWith (joint route D (decision G (e a b))) (encodeTuple [G.elt a,G.elt b]) (init,())).map
          (fun r => (r.1,shared G a b)) := by
  exact DHROMDecisionAdversary.actual G e route M D S L A init hi hl real bounded
