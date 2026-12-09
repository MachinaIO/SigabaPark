import Definitions.Def_Foundations_GQView

open SigabaNeo Foundations SigabaNeo.Lattices.Algo Cslib
open Foundations.GQView Foundations.GQTape

/-- Finite-bit statistical special honest-verifier zero knowledge of the compiled GQ conversation. -/
theorem solution {D : Type} (p q w E B s e c : ℕ) [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (hd : p≠q) (hw : p*q<2^(w+1)) (tight : 2^(w+1)≤2*(p*q))
    (he : e<2^E) (hc : c<2^B) (x : U (p*q)) (test : List Bool → PMF D) (event : Set D) :
    let L := w+1
    let simulated := (simulate w E B s).M.run (encodeTuple [toBits L (p*q),toBits E e,word L (x^e),toBits B c])
    |(((honest w E B s (p*q) e c x).bind test).toOuterMeasure event).toReal -
      ((simulated.bind test).toOuterMeasure event).toReal| ≤ 2*(1/2:ℝ)^s := by
  exact Foundations.GQView.special_hvzk p q w E B s e c hp hq hd hw tight he hc x test event
