import Definitions.Def_Foundations_SigncryptionAEAdversary

open Foundations SigncryptionAEAdversary
open SigabaNeo Cslib ROM SigncryptionAEPorts SigncryptionProtectedAE

/-- The selected-pair ROM hybrid with five client channels and a hidden target key implements the AE integrity experiment, including freshness and final decryption. -/
theorem Foundations.SigncryptionAEAdversary.integrityExperiment (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (M : Fin 5 → Machine) (D : Step 5)
    (S L : ℕ) (A : Machine 5) (input init : Word) (hi : init.length≤S) (cap : replyCap E≤L)
    (real : Realizes ciRoute M D A.time S) (bounded : Bound D A.time S L) :
    AE.ciExp p E (machine ciRoute M S L A input init) =
    (uniformWord p.keyLen).bind fun k =>
      (A.runWith (joint ciRoute D (AE.ciOracle p E k)) input (init,[])).bind fun r =>
        if r.1∈r.2.2 then PMF.pure false else (AE.dec p E k r.1).map fun d => decide (AE.AcceptsMsg p d) := by sorry
