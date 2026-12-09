import Definitions.Def_Foundations_GQTape

open SigabaNeo Foundations SigabaNeo.Lattices.Algo Cslib
open Foundations.GQTape

/-- Tape machines for GQ commitment, response, verification and simulation with canonical unit encodings. -/
theorem solution (L E B n e c : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^L)
    (he : e<2^E) (hc : c<2^B) (y t z : U n) :
    (verify L E B).M.run (encodeTuple [toBits L n,toBits E e,word L y,word L t,toBits B c,word L z]) =
      PMF.pure (encodeTuple [[decide (z^e=t*y^c)]]) := by
  exact Foundations.GQTape.verify_run L E B n e c hn hw he hc y t z
