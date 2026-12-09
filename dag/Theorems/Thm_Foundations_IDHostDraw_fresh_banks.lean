import Definitions.Def_Foundations_IDHostDraw

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDHostDraw 
open Foundations.IDNamedFork (C)
open Cslib.Probability.PMF

/-- Exact sampling of the private attacker coins and both independent challenge banks on work tapes. -/
theorem Foundations.IDHostDraw.fresh_banks (N T r h : ℕ) (x : W) (len : x.length≤N) :
    (stage N T r h).M.run x=(uniformWord T).bind fun bits =>
      (uniformOfFintype (Fin r → C h)).bind fun v => (uniformOfFintype (Fin r → C h)).map fun u =>
        encodeTuple [bits,IDChallengeBankTape.answers (List.ofFn v),IDChallengeBankTape.answers (List.ofFn u),x] := by
  sorry
