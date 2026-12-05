import Definitions.Def_Foundations_RSARevealSelectedRecovery

open Foundations Foundations.RSARevealSelectedRecovery SigabaNeo SigabaNeo.Lattices.Algo
open Foundations.RSARevealSelected (raw)

theorem solution (rp : RSA.Params) (bs : Finset ℕ) (n y v a : W) (pre suf : List W) (left right : List Bool)
    (hl : pre.length=left.length) (hr : suf.length=right.length)
    (width : ∀ z∈[n,y,v]++pre++a::suf,z.length=2*rp.primeBits) :
    (machine rp bs (left++true::right)).run (raw (unary pre.length) v n y (pre++a::suf))=
      (RSARevealRecovery.machine rp bs).M.run (encodeTuple [a,n,y,v]) := by
  exact Foundations.RSARevealSelectedRecovery.marked rp bs n y v a pre suf left right hl hr width
