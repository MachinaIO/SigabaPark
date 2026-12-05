import Definitions.Def_Foundations_GaloisByteTape

open SigabaNeo Foundations Foundations.GaloisBinary Foundations.GaloisByteTape

theorem Foundations.GaloisByteTape.ghash (a c : ℕ) (ha : a < 2^64) (hc : c < 2^64)
    (key d w : W) (hk : key.length=128) (hd : d.length=8*a) (hw : w.length=8*c) :
    let xs := chunks (total a c) (raw a c d w)
    (((machine 128 a c).run (encodeTuple [key,d,w])).map GaloisPolynomial.decode =
      PMF.pure (GaloisBlockEvaluation.series (GaloisPolynomial.decode key) xs)) ∧
    (machine 128 a c).cost ≤ GGMHM.KM*(48000*(total a c+1))^2 := by
  sorry
