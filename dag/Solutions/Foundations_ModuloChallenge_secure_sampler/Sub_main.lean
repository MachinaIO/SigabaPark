import Definitions.Def_Foundations_ModuloChallenge

open Foundations SigabaNeo Cslib Cslib.Probability.PMF ModuloChallenge

theorem solution (p : PRG.Params) (im : Impl PRG.sig) (q : ℕ) [NeZero q]
    (hq : q ≤ 2^p.outLen) (hf : PRG.WellFormed p im) (hs : PRG.Secure p im) (A : Machine) :
    |A.acceptProb ((words p im).map (reduce p q)) -
      A.acceptProb ((uniformOfFintype (ZMod q)).map (residue p))| ≤
      Real.sqrt ((500000*(bound p : ℝ)*A.cost) / 2^p.secBits) +
        ((2^p.outLen % q : ℕ) : ℝ)/(2:ℝ)^p.outLen := by
  exact secure_interval p im q hq hf hs A
