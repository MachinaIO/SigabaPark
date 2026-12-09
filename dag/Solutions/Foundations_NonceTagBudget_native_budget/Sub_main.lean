import Definitions.Def_Foundations_NonceTagBudget

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashAuthTape HashAuthMachine
open NonceTagMachine (signer system params cap)
open Foundations.NonceTagBudget

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig) :
    let B := signCost (cap p f h eps) (CWM.X p f h eps H F)
    NonceMAC.cost (system p f h eps H F) ≤ B+verifierCost (NonceTagVerifier.limit (params p f) B) B := by
  exact Foundations.NonceTagBudget.system_cost p f h eps H F
