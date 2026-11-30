import Definitions.Def_Foundations_HashPairBudget
import Definitions.Def_Foundations_ElGamal_Machines

open Foundations Foundations.HashPairBudget SigabaNeo

theorem Foundations.HashPairBudget.multi_bits (p : UHF.Params) (I : Impl UHF.sig) (outBits : ℕ)
    (h : UHF.ComputationalUHF p I) (hbits : 2 ^ (2 * outBits) * budget p ≤ 2 ^ p.secBits) :
    ∀ A : Machine, WinBits outBits A.cost (prob (UHF.muhfExp p I A) (· = true)) := by
  sorry
