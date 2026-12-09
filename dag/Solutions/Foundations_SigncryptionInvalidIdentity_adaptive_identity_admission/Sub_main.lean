import Definitions.Def_Foundations_SigncryptionInvalidIdentity

open Foundations
open Foundations.SigncryptionInvalidIdentity SigabaNeo Cslib

theorem solution {U α : Type} (p : Signcryption.Params) (S R : (List Bool)) (O : Fin 6 × (List Bool) → StateT U PMF (List Bool))
    (A : ProbOracleComp (fun _ : Q=>(List Bool)) α) (u : U) :
    ProbOracleComp.runWith (physical p S R O) A u =
      ProbOracleComp.runWith (fun q s=>serve O (ideal p S R q) s) A u := by
  exact Foundations.SigncryptionInvalidIdentity.adaptive p S R O A u
