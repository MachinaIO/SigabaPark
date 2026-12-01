import Definitions.Def_Foundations_FDHVerifyPost

open Foundations SigabaNeo Cslib ROM IDHostCircuit FDHVerifyPost

/-- The bounded verifier postprocessor executes public TDP evaluation, checks the input and signature lengths, and compares its decoded image with the received digest. -/
theorem solution (tp : TDF.Params) (M : Machine) (w T : ℕ) (v dig : Word) (hv : v.length≤T+1) (hy : dig.length≤w) :
    (machine tp M w T).run (encodeTuple [dig,v]) =
      (M.run (encodeTuple [TDF.paramsWord tp,nth 1 v,nth 3 v])).map (fun z => answer T w v dig (StreamCipher.dec1 z)) := by
  exact FDHVerifyPost.run tp M w T v dig hv hy
