import Definitions.Def_Foundations_RSARevealRecovery

open Foundations Foundations.RSARevealRecovery SigabaNeo SigabaNeo.Lattices.Algo

theorem Foundations.RSARevealRecovery.unit_blinder_recovery {n : ℕ} [NeZero n] (rp : RSA.Params) (bs : Finset ℕ) (y : ℕ) (a v : (ZMod n)ˣ)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) :
    let w:=2*rp.primeBits
    (machine rp bs).M.run (encodeTuple (ws w (a:ZMod n).val n y (v:ZMod n).val))=
      PMF.pure (toBits w ((v/a : (ZMod n)ˣ):ZMod n).val) := by
  sorry
