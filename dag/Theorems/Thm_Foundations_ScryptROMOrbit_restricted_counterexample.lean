import Definitions.Def_Foundations_ScryptROMRestricted

namespace Foundations.ScryptROMOrbit
open Cslib.Probability.PMF ScryptParallelROM

theorem restricted_counterexample (n : ℕ) (hn : 64≤n) :
    1/(8*((n:ℝ)+1)^2) ≤
      chance (uniformOfFintype (Word n → Word n)) {h | (oneQuery n).eval h = scrypt h 0 n} ∧
      (oneQuery n).memory = n := by sorry

end Foundations.ScryptROMOrbit
