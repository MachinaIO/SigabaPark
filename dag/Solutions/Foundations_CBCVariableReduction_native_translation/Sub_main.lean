import Definitions.Def_Foundations_CBCVariableReduction

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR
open CBCOracleTagTape (W)
open CBCVariablePhases (clock phases prog)
open CBCVariableLaw (answer)
open Foundations.CBCVariableReduction

theorem solution (n L : ℕ) (hn : 0<n) (f : W → W) (hf : ∀ z : W,z.length=n → (f z).length=n)
    (x y : W) (A : Machine 1) :
    (reduction n L x A).runWith (PRF.evalOracle n (fun z => PMF.pure (f z))) y () =
    A.runWith (outer n L hn f) x () := by
  exact Foundations.CBCVariableReduction.law n L hn f hf x y A
