import Definitions.Def_Foundations_ScryptParallelROM

open Foundations.ScryptParallelROM

theorem Foundations.ScryptParallelROM.finiteDomain_ceiling (n k : ℕ) (hn : 0<n) (x : Word n) :
    ∃ d ≥ 2^n, ∀ h : Word n → Word n, (census n d x).eval h = scrypt h x d ∧
      k*(census n d x).memory < n*d^2 := by sorry
