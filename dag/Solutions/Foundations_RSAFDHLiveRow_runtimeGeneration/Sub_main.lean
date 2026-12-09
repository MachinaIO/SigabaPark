import Definitions.Def_Foundations_RSAFDHLiveRow

open Foundations RSAFDHLiveRow
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot
open Foundations.RSAFDHLiveRow

/-- On a runtime RSA challenge the native fresh-row generator returns a correctly correlated programmed public image and hidden blinder, with bounded rejection timeout. -/
theorem solution (w e b T n y : ℕ) (mark : Bool) (hn : 1<n) (hw : n<2^w) (hy : y<n) (hb : b<n) :
    (RSAFDHLiveRow.machine w e b T mark).run (RSABlinderTrial.input w n y)=
      ((RSARevealRetryMachine.machine w e b T).run (RSARevealTableMachine.argWord w n y mark)).map (row w e n y mark) := by
  exact RSAFDHLiveRow.run w e b T n y mark hn hw hy hb
