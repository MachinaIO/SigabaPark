import Definitions.Def_Foundations_RSAFDHIntervalDomination

open Foundations SigabaNeo Cslib NumberKit RSA RSATDF RSARevealFairTape RSARevealRange RSAFDHIntervalDomination

/-- An ideal interval blinder is dominated by the compiled fair-bit retry machine with additive error equal to three quarters raised to its retry count. -/
theorem solution {n : ℕ} [NeZero n] (l e T : ℕ) (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l))
    (hb : bound l<n) (interval : n≤4*bound l) (u : (ZMod n)ˣ) (perm : Function.Bijective (image e u)) :
    let S := accepted e (bound l) hb u
    let ok : S.Nonempty := existsBlinder l e hb u perm
    Dominated ((Probability.PMF.uniformOfFinset S ok).map some)
      (((RSARevealRetryMachine.machine (2*l) e (bound l) T).run
        (RSABlinderTrial.input (2*l) n (u:ZMod n).val)).map RSARevealRetryMachine.decode) 1 ((3/4:ℝ)^T) := by
  exact RSAFDHIntervalDomination.physical l e T hl hn hw hb interval u perm
