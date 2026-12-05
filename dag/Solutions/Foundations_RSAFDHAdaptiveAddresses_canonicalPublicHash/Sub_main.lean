import Definitions.Def_Foundations_RSAFDHAdaptiveAddresses

open Foundations RSAFDHAdaptiveAddresses
open SigabaNeo Cslib ROM FDHWholeOracle FDHAdaptiveTableSplit

/-- Each public ROM answer in ordinary RSA-FDH is exactly the signing slice or its independent complementary coordinate, including overlength inputs. -/
theorem solution {h : ROM.Params} {n : ℕ} [NeZero n] (m L : ℕ) (room : m≤h.maxInput)
    (inside : (a : {a : Row (h:=h) // atWidth m a}) → Cell (h:=h))
    (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) (x : Word) :
    (RSAFDHMachineGame.plain (n:=n) m h.outLen L (spare m outside)).hash
      (fun j => inside (slice m room j)) x=read h (merge (atWidth m) inside outside) (true,x) := by
  exact RSAFDHAdaptiveAddresses.publicRead m L room inside outside x
