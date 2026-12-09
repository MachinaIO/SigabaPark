import Definitions.Def_Foundations_ScryptParallelROM

open Foundations.ScryptParallelROM

theorem solution (n k : ℕ) (hn : 0 < n) (hk : k < 2^n) (x : Word n)
    (h : Word n → Word n) : (census n (2^n) x).eval h = scrypt h x (2^n) ∧
      k*(census n (2^n) x).memory < n*(2^n)^2 := by
  exact census_family n k hn hk x h
