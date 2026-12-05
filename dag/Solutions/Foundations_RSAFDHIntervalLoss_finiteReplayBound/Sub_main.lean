import Definitions.Def_Foundations_RSAFDHIntervalLoss

open Classical Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM RSATDF RSATDF.MachCommon RSARevealKeyGame FDHGeneratedKeyGame FDHAdaptiveTableSplit RSAFDHAdaptiveAddresses RSAFDHMachineGame RSAFDHWordDriver RSARevealExperiment RSARevealBounded FDHMachineStrategy RSAFDHIntervalLoss

/-- The full native ROM forgery probability is bounded by 2.72 times one plus the signing-query budget times the prime-averaged finite single-challenge replay and interval-retry defect, plus the independent native key-generation defect. -/
theorem solution (c : Gen.Cfg) (tp : TDF.Params) (rp : RSA.Params) (G T Q : ℕ) (fb : ℕ × ℕ)
    (p : Signature.Params) (h : ROM.Params) (m : ℕ) (A : Machine 2) (ha : RSA.Admissible rp)
    (spec : c.Spec rp.primeBits (dWidth rp)) (ok : fb∈RSA.primePairs rp.primeBits rp.e)
    (room : m≤h.maxInput) (lens : p.msgLens={m}) (width : h.outLen=2*rp.primeBits-2)
    (queries : ∀ (k : Pair rp.primeBits rp.e) (o : Outside h m) (b : BitString A.time) ys,
      (client (plain (n:=modulus k) m h.outLen (2*rp.primeBits) (spare m o)) ys A
        (encodeTuple [Signature.paramsWord p,RSA.natWord (2*rp.primeBits) (modulus k)]) (List.ofFn b)).IsQueryBounded Q) :
    letI : Nonempty (Pair rp.primeBits rp.e) := ⟨⟨fb,ok⟩⟩
    let small := rangeKey rp h ha width
    let rate := fun (k : Pair rp.primeBits rp.e) (o : Outside h m) (b : Word) =>
      let S := strategy (plain (n:=modulus k) m h.outLen (2*rp.primeBits) (spare m o)) A
        (encodeTuple [Signature.paramsWord p,RSA.natWord (2*rp.primeBits) (modulus k)]) b
      (∑ y : ZMod (modulus k),finiteSingle Q rp.e (2^h.outLen) T (small k) (driver h.outLen (small k) S) (A.time+1) y)/(modulus k)
    prob (ROMSignature.forgeExp h p (RSAFDHIntervalGame.impl c tp rp G fb p h m) none A) (Signature.Wins p) ≤
      2.72*(Q+1)*(avg (Probability.PMF.uniformOfFintype (Pair rp.primeBits rp.e)) (fun k => aux h m A.time (rate k))+
        Fintype.card (Msg m)*(3/4:ℝ)^T)+2*(primeRate rp)^G := by
  exact RSAFDHIntervalLoss.bounded c tp rp G T Q fb p h m A ha spec ok room lens width queries
