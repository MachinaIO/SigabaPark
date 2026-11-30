import Definitions.Def_Foundations_NoncePadCompiler

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.Relay
open CWR
open Foundations.NoncePadCompiler

theorem solution (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig) (A : Machine 1) :
    (compiled pM pF hashKeyLen eps hImpl A).cost ≤ factor pM pF hashKeyLen eps hImpl*A.cost := by
  exact Foundations.NoncePadCompiler.cost pM pF hashKeyLen eps hImpl A
