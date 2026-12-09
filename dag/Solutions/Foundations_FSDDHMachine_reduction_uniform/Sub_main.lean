import Definitions.Def_Foundations_FSDDHMachine

open Foundations
open SigabaNeo Cslib ROM DLog SigabaNeo.Lattices.Algo NumberKit RSAHashStages RSAHashWires ShamirRoot GQTape
open Foundations.FSDDHMachine

theorem solution (P : ZpParams) (z : ℕ) (b : Bool) (hv : P.Valid) (s : W) (hs : s.length=z) (m n : Schnorr.Stmt P) (u v a : ℕ) :
    let x := packet P s m n
    let V := P.elt v
    let U := P.elt u
    let Y := P.elt a
    let mm := ((if b then n.val else m.val : ℕ)*(val Y : ZMod P.p))
    let ws := [x,U,V,Y]
    let q := eval id (encodeTuple ws) ws (args P z b)
    (arithmetic P.width).M.run q=PMF.pure (encodeTuple [Schnorr.grp P mm.val]) := by
  apply FSDDHMachine.masked <;> assumption
