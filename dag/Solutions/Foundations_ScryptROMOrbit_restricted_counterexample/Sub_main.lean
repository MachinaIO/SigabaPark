import Definitions.Def_Foundations_ScryptROMRestricted

open Foundations Foundations.ScryptROMOrbit
open Cslib.Probability.PMF ScryptParallelROM

theorem solution (n : ℕ) (hn : 64≤n) :
    1/(8*((n:ℝ)+1)^2) ≤
      chance (uniformOfFintype (Word n → Word n)) {h | (oneQuery n).eval h = scrypt h 0 n} ∧
      (oneQuery n).memory = n := by
  exact Foundations.ScryptROMOrbit.linear_difficulty n hn
