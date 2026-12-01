import Definitions.Def_Foundations_SigncryptionGateMachine

open Foundations SigncryptionGateMachine
open SigabaNeo Cslib ROM SigncryptionGatePort SigncryptionGateTape
open SigncryptionAEPorts SigncryptionProtectedAE
open Foundations.SigncryptionGateMachine

/-- The compiled AE confidentiality adversary suppresses protected requests before selection and preserves the AE challenger transcript for either challenge bit. -/
theorem solution (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool)
    (M : Fin 6 → Machine) (D : Step 6) (S L : ℕ) (A : Machine 6) (input init : Word)
    (hi : init.length≤S) (cap : replyCap E≤L)
    (real : Realizes SigncryptionAEAdversary.ccaRoute M D (SigncryptionGateMachine.machine ccaOpen ccaSelect L A).time S)
    (bounded : Bound D (SigncryptionGateMachine.machine ccaOpen ccaSelect L A).time S L) :
    AE.ccaExp p E single bit (SigncryptionAEPorts.machine SigncryptionAEAdversary.ccaRoute M S L (SigncryptionGateMachine.machine ccaOpen ccaSelect L A) input init) =
      (uniformWord p.keyLen).bind fun k =>
      (A.runWith (SigncryptionGateMachine.host ccaOpen ccaSelect L (joint SigncryptionAEAdversary.ccaRoute D (AE.ccaOracle p E single bit k))) input (false,init,[])).map
        (fun r => (r.1,r.2.2.2)) := by
  exact SigncryptionGateMachine.confidentiality p E single bit M D S L A input init hi cap real bounded
