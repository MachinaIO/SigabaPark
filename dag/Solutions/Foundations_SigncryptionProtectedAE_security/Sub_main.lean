import Definitions.Def_Foundations_SigncryptionProtectedAE

open Foundations SigabaNeo SigncryptionProtectedAE

/-- In the protected-channel subgame after ROM key replacement, AE integrity and either multi-challenge or single-challenge AE confidentiality transfer with zero bit loss and identical adversary cost. -/
theorem solution (p : Cipher.Params) (E : Impl AE.sig) :
    (AE.CISecure p E → ∀ A : Machine 1, WinBits p.secBits A.cost (prob (ciGame p E A) (·=true))) ∧
    (∀ single : Bool, (if single then AE.OneCCASecure p E else AE.CCASecure p E) →
      ∀ A : Machine 2, IndistBits p.secBits A.cost (outputsOne (ccaGame p E single false A))
        (outputsOne (ccaGame p E single true A))) := by
  constructor
  · intro h A
    simpa only [ciLaw] using h A
  · intro single h A
    simp only [outputLaw]
    cases single <;> exact h A
