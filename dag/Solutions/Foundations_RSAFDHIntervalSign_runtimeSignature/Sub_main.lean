import Definitions.Def_Foundations_RSAFDHIntervalSign

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM RSATDF RSATDF.MachCommon RSAFDHIntervalSign

/-- Given the encoded generated trapdoor and message, the compiled native signer returns the interval RSA root of the shared oracle digest and preserves the joint oracle state. -/
theorem solution (tp : TDF.Params) (rp : RSA.Params) (p : Signature.Params) (m w n d : ℕ)
    (hl : 3≤rp.primeBits) (hn : n<2^(2*rp.primeBits)) (hb : 2^w<n) (hd : d<2^dWidth rp)
    (msg : Word) (hm : msg.length=m) {S : Type} (O : Fin 1 × Word → StateT S PMF Word) (s : S)
    (size : ∀ r∈(O (0,msg) s).support,r.1.length=w) :
    (machine tp rp p m w).runWith O (encodeTuple [Signature.paramsWord p,skWord rp n d,msg]) s =
      (O (0,msg) s).map (fun r => (encodeTuple [RSAFDHSigningCall.root (2*rp.primeBits) n d r.1],r.2)) := by
  exact RSAFDHIntervalSign.signed tp rp p m w n d hl hn hb hd msg hm O s size
