import Definitions.Def_Foundations_RSAFDHIntervalVerify

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM IDHostCircuit RSAFDHIntervalPacket FDHGeneratedKeyGame FDHAdaptiveTableSplit FDHSignatureExperiment RSAFDHAdaptiveAddresses RSAFDHMachineGame RSAFDHIntervalVerify

/-- On any runtime modulus, the deterministic native verifier returns the interval game decision for every message and signature under each decomposition of the shared random oracle. -/
theorem solution {n : ℕ} [NeZero n] (p : Signature.Params) (h : ROM.Params) (L m e : ℕ)
    (room : m≤h.maxInput) (hw : n<2^L) (hb : 2^h.outLen<n)
    (i : ROMSignature.Implementation) (installed : i.machine Signature.Alg.verify=machine (size p L h.outLen m) e)
    (inside : (j : {j : Row (h:=h) // atWidth m j}) → Cell (h:=h))
    (outside : (j : {j : Row (h:=h) // ¬atWidth m j}) → Cell (h:=h)) (msg sg : Word) :
    let ys := fun j => inside (slice m room j)
    let test := fun j (v : ZMod n) => decide (v^e=((RSAFDHRangeROM.rank h.outLen hb).symm (BitString.equivFin h.outLen (ys j))).val)
    eval h (merge (atWidth m) inside outside) (first i Signature.Alg.verify p [toBits L n,msg,sg])=
      PMF.pure (encBit (FDHAdaptiveReplay.verify (RSAFDHMachineGame.read m) (residue L) test msg sg)) := by
  exact RSAFDHIntervalVerify.eager p h L m e room hw hb i installed inside outside msg sg
