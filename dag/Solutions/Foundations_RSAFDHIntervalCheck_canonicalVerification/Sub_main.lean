import Definitions.Def_Foundations_RSAFDHIntervalCheck

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM GGMHM RSAFDHIntervalCheck

/-- On bounded canonical fields the compiled verifier accepts exactly a residue below the public modulus whose public power equals the one-based digest. -/
theorem solution (L w n e a : ℕ) (y : Word) (hw : n<2^L) (hn : 1<n) (ha : a<2^L)
    (hy : y.length=w) (interval : 2^w<n) :
    (machine L w e).M.run (encodeTuple [[true],toBits L n,toBits L a,y]) =
      PMF.pure (encodeTuple [[decide (a<n ∧ a^e%n=val y+1)]]) := by
  exact RSAFDHIntervalCheck.checkRun L w n e a y hw hn ha hy interval
