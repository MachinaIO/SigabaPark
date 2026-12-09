import Definitions.Def_Foundations_RSAFDHIntervalGame

open Classical Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM RSATDF RSATDF.MachCommon FDHGeneratedKeyGame FDHAdaptiveTableSplit RSAFDHAdaptiveAddresses RSAFDHMachineGame FDHSignatureExperiment RSAFDHIntervalGame

/-- Conditioned on any generated RSA prime pair, the full native ROM forgery game with the compiled signer and verifier equals the adaptive interval replay averaged over complementary hash values, signing-domain hash values and forger coins. -/
theorem solution (c : Gen.Cfg) (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ)
    (p : Signature.Params) (h : ROM.Params) (m : ℕ) (A : Machine 2)
    (ha : RSA.Admissible rp) (spec : c.Spec rp.primeBits (dWidth rp)) (room : m≤h.maxInput)
    (lens : p.msgLens={m}) (P Q : ℕ) [NeZero (P*Q)] (pq : (P,Q)∈RSA.primePairs rp.primeBits rp.e)
    (hb : 2^h.outLen<P*Q) (perm : Function.Bijective (fun x : ZMod (P*Q) => x^rp.e)) :
    let i := impl c tp rp T fb p h m
    let k := RSAFDHIntervalKeys.keyPair c rp (P,Q)
    (RSAFDHIntervalKeys.game h p i none A k).map (fun z => decide (Signature.Wins p z)) =
      (Probability.PMF.pi (fun _ : {a : Row (h:=h) // ¬atWidth m a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind
      fun outside => (uniformWord A.time).bind fun coins =>
      (Probability.PMF.pi (fun _ : Msg m => Probability.PMF.uniformOfFintype (Cell (h:=h)))).map
        fun ys => (RSAFDHWordDriver.forge h.outLen rp.e hb perm
          (FDHMachineStrategy.strategy (plain (n:=P*Q) m h.outLen (2*rp.primeBits) (spare m outside)) A
            (encodeTuple [Signature.paramsWord p,k.1]) coins) (A.time+1) ys).isSome := by
  exact RSAFDHIntervalGame.fixed c tp rp T fb p h m A ha spec room lens P Q pq hb perm
