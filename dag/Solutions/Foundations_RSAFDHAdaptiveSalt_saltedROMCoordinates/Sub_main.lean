import Definitions.Def_Foundations_RSAFDHAdaptiveSalt

open Foundations RSAFDHAdaptiveSalt
open Classical SigabaNeo Cslib ROM FDHWholeOracle FDHGeneratedKeyGame RSAFDHMachineGame

/-- Both RSA-FDH salt branches arise from their canonical coordinates of the genuine bounded ROM, with exact public answers even on malformed frames. -/
theorem solution {n : ℕ} [NeZero n] (h : ROM.Params) (m L e : ℕ) (room : 2*m+4≤h.maxInput) (hb : 2^h.outLen<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (f : Values h) (q : Word) :
    let other := fun w => FDHWholeOracle.read h f (true,w)
    (pair m h.outLen L hb other).hash (fun j b => roots h m e room hb perm f (j,b)^e) q=other q := by
  exact RSAFDHAdaptiveSalt.publicRead h m L e room hb perm f q
