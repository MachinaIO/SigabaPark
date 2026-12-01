import Definitions.Def_Foundations_RSARevealInversionOutputs

open Foundations Foundations.RSARevealInversionOutputs SigabaNeo SigabaNeo.Lattices.Algo

theorem Foundations.RSARevealInversionOutputs.unit_transcript_inversion (rp : RSA.Params) (bs : Finset ℕ) {n : ℕ} [NeZero n] (y : ℕ) (x a : (ZMod n)ˣ)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (pre suf : List ℕ) (l r : List Bool)
    (hl : pre.length=l.length) (hr : suf.length=r.length) :
    let w:=2*rp.primeBits
    (RSARevealSelectedRecovery.machine rp bs (l++true::r)).run
      (stream w n y (a:ZMod n).val ((x*a : (ZMod n)ˣ):ZMod n).val pre suf)=PMF.pure (toBits w (x:ZMod n).val) := by
  sorry
