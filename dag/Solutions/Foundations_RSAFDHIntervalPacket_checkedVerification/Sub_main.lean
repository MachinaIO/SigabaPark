import Definitions.Def_Foundations_RSAFDHIntervalPacket

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM IDHostCircuit RSAFDHIntervalPacket

/-- The bounded verifier checks every field width before accepting a runtime residue whose public power equals the one-based digest. -/
theorem solution (a : Size) (e n : ℕ) (v y : Word) (fit : (encodeTuple [y,v]).length≤cap a)
    (key : valid a v y → nth 1 v=toBits a.L n) (hw : n<2^a.L) (hb : 2^a.w<n) :
    (post a e).M.run (encodeTuple [y,v])=PMF.pure (encodeTuple [[accept a e n v y]]) := by
  exact RSAFDHIntervalPacket.run a e n v y fit key hw hb
