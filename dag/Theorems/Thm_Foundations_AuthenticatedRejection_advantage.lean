import Definitions.Def_Foundations_AuthenticatedRejection

open SigabaNeo Foundations Foundations.AuthenticatedRejection

theorem Foundations.AuthenticatedRejection.advantage (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool)
    (A : Machine 2) :
    let rej := fun b => game p impl one b true A
    |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      |outputsOne (rej false) - outputsOne (rej true)| +
      prob (rej false) (fun y => y.2.2 = true) + prob (rej true) (fun y => y.2.2 = true) := by
  sorry
