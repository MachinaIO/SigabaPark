import Definitions.Def_Foundations_RSAFDHSigningBits

open Foundations SigabaNeo Cslib RSARevealResidues RSAFDHBranch RevealInversion RSAFDHPairedInverter RSAFDHSigningBits

/-- In the randomized RSA-FDH ROM reduction, the ideal one-bit PRF answers coincide exactly with the persistent signing-bit table used by the paired-root inverter. The clocked PRF distinguisher incurs the native squared-advantage bit bound at its actual description-inclusive cost. -/
theorem Foundations.RSAFDHSigningBits.switch (p : PRF.Params) (P : Impl PRF.sig) (h : PRF.Secure p P) (width : p.outLen=1)
    (B : Machine 1) {n : ℕ} (e t : ℕ) (A : Forger (Message p.inLen) n)
    (roots : Message p.inLen → Bool → Z n) :
    IndistBits p.secBits B.cost (outputsOne (PRF.prfExp p (PRF.realFun p P) B)) (outputsOne (bitGame p B)) ∧
    (PRF.idealFun p).bind (fun g => ProbOracleComp.runWith (PRF.evalOracle p.inLen g)
      (driver e A roots t []) ()) =
    (Probability.PMF.uniformOfFintype (Message p.inLen → Bool)).map (fun b =>
      (run A (fun i c => (roots i c)^e) (fun i => some (signed roots b i)) t [],())) := by sorry
