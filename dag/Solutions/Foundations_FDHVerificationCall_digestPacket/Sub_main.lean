import Definitions.Def_Foundations_FDHVerificationCall

open Foundations SigabaNeo Cslib ROM IDHostCircuit FDHVerificationCall

/-- The one-port native verifier passes the bounded digest and request prefix to the compiled public check. -/
theorem solution {S : Type} (O : Fin 1 × Word → StateT S PMF Word) (T w : ℕ) (P : Machine)
    (x : Word) (s : S) :
    let v := x.take (T+1)
    (machine T w P).runWith O x s =
      (O (0,nth 2 v) s).bind (fun a => (P.run (encodeTuple [a.1.take w,v])).map (fun z => (z,a.2))) := by
  exact FDHVerificationCall.law O T w P x s
