import Definitions.Def_Foundations_SigncryptionAEAdversary

open Foundations SigncryptionAEAdversary
open SigabaNeo Cslib ROM SigncryptionAEPorts SigncryptionProtectedAE

/-- The selected-pair six-port ROM hybrid reproduces the AE confidentiality experiment with a single or reusable challenge, preserving the issued-ciphertext log. -/
theorem solution (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool)
    (M : Fin 6 → Machine) (D : Step 6) (S L : ℕ) (A : Machine 6) (input init : Word)
    (hi : init.length≤S) (cap : replyCap E≤L)
    (real : Realizes ccaRoute M D A.time S) (bounded : Bound D A.time S L) :
    AE.ccaExp p E single bit (machine ccaRoute M S L A input init) =
    (uniformWord p.keyLen).bind fun k =>
      (A.runWith (joint ccaRoute D (AE.ccaOracle p E single bit k)) input (init,[])).map
        (fun r => (r.1,r.2.2)) := by
  exact SigncryptionAEAdversary.cca p E single bit M D S L A input init hi cap real bounded
