import Definitions.Def_Foundations_GQExtract

open SigabaNeo Foundations SigabaNeo.Lattices.Algo Cslib
open Foundations.GQExtract

/-- A two-transcript GQ root extractor for distinct challenges modulo a prime public exponent. -/
theorem solution {n : ℕ} [NeZero n] (w B e : ℕ) (y t z z' : GQTape.U n) (c c' : Fin e)
    (hn : 1<n) (hw : n<2^w) (hB : 0<B) (he : e.Prime) (hc : c.val<2^B) (hc' : c'.val<2^B)
    (hne : c≠c') (ha : z^e=t*y^c.val) (hb : z'^e=t*y^c'.val) :
    ∃ x : GQTape.U n, x^e=y ∧ (extractor w B e).M.run
      (encodeTuple [toBits w n,GQTape.word w y,toBits B c.val,GQTape.word w z,toBits B c'.val,GQTape.word w z']) =
      PMF.pure (GQTape.word w x) := by
  exact Foundations.GQExtract.extract_run w B e y t z z' c c' hn hw hB he hc hc' hne ha hb
