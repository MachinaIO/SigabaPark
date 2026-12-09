import Definitions.Def_Foundations_RSAFDHRootMachine

open Foundations SigabaNeo Cslib ROM SigabaNeo.Lattices.Algo RSAFDHRootMachine

/-- RSA-FDH interval conversion and root calculation. A native tape machine computes the book’s one-based RSA hash representative from each ROM word and outputs its modular power for all residues. -/
theorem solution {n : ℕ} [NeZero n] (w L E d : ℕ) (hn : n<2^L) (hb : 2^w<n) (hd : d<2^E)
    (x : BitString w) :
    let a := ((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w x)).val
    (machine L E n d).run (List.ofFn x) = PMF.pure (encodeTuple [toBits L (a^d).val]) := by
  exact RSAFDHRootMachine.intervalRoot w L E d hn hb hd x
