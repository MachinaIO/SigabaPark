import Definitions.Def_Foundations_RSAFDHIntervalMethods

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM RSATDF RSATDF.MachCommon FDHGeneratedKeyGame FDHSignatureExperiment FDHAdaptiveTableSplit RSAFDHAdaptiveAddresses RSAFDHMachineGame RSAFDHIntervalMethods

/-- On every supported RSA prime pair, at every signing coordinate and for every fixed full ROM table, the actual native signer returns the restricted RSA root used in the adaptive reveal experiment. -/
theorem solution (c : Gen.Cfg) (rp : RSA.Params) (ha : RSA.Admissible rp) (spec : c.Spec rp.primeBits (dWidth rp))
    (P Q : ℕ) [NeZero (P*Q)] (pq : (P,Q)∈RSA.primePairs rp.primeBits rp.e)
    (tp : TDF.Params) (h : ROM.Params) (p : Signature.Params) (m : ℕ) (room : m≤h.maxInput)
    (hb : 2^h.outLen<P*Q) (perm : Function.Bijective (fun z : ZMod (P*Q) => z^rp.e))
    (i : ROMSignature.Implementation) (ins : i.machine Signature.Alg.sign=RSAFDHIntervalSign.machine tp rp p m h.outLen)
    (inside : (a : {a : Row (h:=h) // atWidth m a}) → Cell (h:=h))
    (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) (x : Word) (j : Msg m)
    (msg : RSAFDHMachineGame.read m x=some j) :
    let k := RSAFDHIntervalKeys.keyPair c rp (P,Q)
    let ys := fun u => inside (slice m room u)
    let roots := (RSAFDHRangeROM.table h.outLen rp.e hb perm).symm ys
    eval h (merge (atWidth m) inside outside) (FDHSignatureExperiment.first i Signature.Alg.sign p [k.2,x])=
      PMF.pure (toBits (2*rp.primeBits) (roots.val j).val) := by
  exact RSAFDHIntervalMethods.signing c rp ha spec P Q pq tp h p m room hb perm i ins inside outside x j msg
