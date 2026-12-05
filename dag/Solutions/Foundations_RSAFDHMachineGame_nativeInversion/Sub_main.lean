import Definitions.Def_Foundations_RSAFDHMachineGame

open Foundations SigabaNeo Cslib ROM FDHMachineStrategy RSAFDHMachineGame RSAFDHWordDriver RSARevealBounded RSARevealExperiment

/-- Ordinary RSA-FDH security in the fixed-key eager ROM. For each fixed coin tape of the word-machine forger the finite RSA inversion experiment has factor 2.72 times the clock plus one and additive finite sampling error. -/
theorem solution {n : ℕ} [NeZero n] (m w L p q e T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : 2^w<n) (width : n≤4*2^w)
    (perm : Function.Bijective (fun x : ZMod n => x^e))
    (other : Word → Word) (A : Machine 2) (input coins : Word) :
    let S := strategy (plain (n:=n) m w L other) A input coins
    (∑ hash, if (forge w e hb perm S (A.time+1) hash).isSome then (1:ℝ) else 0) /
      Fintype.card (Msg m → BitString w) ≤
    2.72*(A.time+1)*((∑ y : ZMod n, finiteSingle A.time e (2^w) T hb (driver w hb S) (A.time+1) y)/n +
      Fintype.card (Msg m)*(3/4:ℝ)^T) := by
  exact RSAFDHMachineGame.inversion m w L p q e T hp hq hne hn he hepos hb width perm other A input coins
