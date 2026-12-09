import Definitions.Def_Foundations_SigncryptionGateMachine

open Foundations SigncryptionGateMachine
open SigabaNeo Cslib ROM SigncryptionGatePort SigncryptionGateTape
open SigncryptionAEPorts SigncryptionProtectedAE
open Foundations.SigncryptionGateMachine

/-- The compiled AE integrity adversary forwards target encryption only after an observed successful identity selection and applies genuine AE final decryption. -/
theorem solution (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (M : Fin 5 → Machine) (D : Step 5)
    (S L : ℕ) (A : Machine 5) (input init : Word) (hi : init.length≤S) (cap : replyCap E≤L)
    (real : Realizes SigncryptionAEAdversary.ciRoute M D (SigncryptionGateMachine.machine ciOpen ciSelect L A).time S)
    (bounded : Bound D (SigncryptionGateMachine.machine ciOpen ciSelect L A).time S L) :
    AE.ciExp p E (SigncryptionAEPorts.machine SigncryptionAEAdversary.ciRoute M S L (SigncryptionGateMachine.machine ciOpen ciSelect L A) input init) =
      (uniformWord p.keyLen).bind fun k =>
      (A.runWith (SigncryptionGateMachine.host ciOpen ciSelect L (joint SigncryptionAEAdversary.ciRoute D (AE.ciOracle p E k))) input (false,init,[])).bind fun r =>
        if r.1∈r.2.2.2 then PMF.pure false else (AE.dec p E k r.1).map fun d => decide (AE.AcceptsMsg p d) := by
  exact SigncryptionGateMachine.integrity p E M D S L A input init hi cap real bounded
