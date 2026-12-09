import Definitions.Def_Foundations_RSAFDHUnblind

open Foundations RSAFDHUnblind
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashWires RSAHashStages

/-- The native RSA-FDH unblinder returns a root of the original challenge from the masked forgery for every unit blinder and arbitrary RSA public exponent. -/
theorem solution (L n e : ℕ) [NeZero n] (hn : n<2^L) (hn1 : 1<n) (a : (ZMod n)ˣ) (z y : ZMod n)
    (masked : z^e=(a : ZMod n)^e*y) :
    ∃ x : ZMod n,x^e=y ∧ (RSAFDHUnblind.machine L).run
      (encodeTuple [toBits L (a : ZMod n).val,toBits L n,toBits L z.val])=PMF.pure (encodeTuple [toBits L x.val]) := by
  exact RSAFDHUnblind.extract L n e hn hn1 a z y masked
