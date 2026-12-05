import Definitions.Def_Foundations_NoncePadCompiler

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.Relay
open CWR
open Foundations.NoncePadCompiler

theorem solution (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig) (O : Fin 1 × List Bool → StateT Unit PMF (List Bool)) (A : Machine 1) (x : List Bool) :
    (compiled pM pF hashKeyLen eps hImpl A).runWith O x () =
      (uniformWord hashKeyLen).bind fun k =>
        (A.runWith (ORf pM pF hashKeyLen eps hImpl O) [] (some k,())).map fun y => (y.1,y.2.2) := by
  exact Foundations.NoncePadCompiler.sampled pM pF hashKeyLen eps hImpl O A x
