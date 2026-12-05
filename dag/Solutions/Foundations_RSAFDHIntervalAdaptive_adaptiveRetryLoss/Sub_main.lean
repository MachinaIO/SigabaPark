import Definitions.Def_Foundations_RSAFDHIntervalAdaptive

open Foundations SigabaNeo Cslib ROM NumberKit RSATDF RSARevealRange RSARevealFairTape RSAFDHIntervalDomination

/-- For a client issuing at most N adaptive blinding queries, replacing ideal interval blinders with the decoded compiled retry machine loses at most N times the per-address timeout probability. -/
theorem solution {K X : Type} [DecidableEq K] {n : ℕ} [NeZero n] (l e T N : ℕ)
    (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l)) (hb : bound l<n) (hi : n≤4*bound l)
    (u : K → (ZMod n)ˣ) (perm : ∀ k,Function.Bijective (image e (u k)))
    (C : OracleComp (fun _ : K => Option ℕ) X) (clock : C.IsCostBounded (fun _ => 1) N)
    (s : List (K × Option ℕ)) :
    let F := fun k => (Probability.PMF.uniformOfFinset (accepted e (bound l) hb (u k))
      (existsBlinder l e hb (u k) (perm k))).map some
    let G := fun k => ((RSARevealRetryMachine.machine (2*l) e (bound l) T).run
      (RSABlinderTrial.input (2*l) n (u k:ZMod n).val)).map RSARevealRetryMachine.decode
    Dominated ((OracleComp.interpret (memoize F) C).run s) ((OracleComp.interpret (memoize G) C).run s)
      1 (N*(3/4:ℝ)^T) := by
  exact RSAFDHIntervalAdaptive.adaptive l e T N hl hn hw hb hi u perm C clock s
