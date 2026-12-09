import Definitions.Def_Foundations_RSAFDHReplayProbability

open Foundations RSAFDHReplayProbability
open Classical SigabaNeo Cslib ROM RSAFDHMachineGame RSAFDHWordDriver FDHMachineStrategy
open RSARevealBounded RSARevealExperiment

/-- The conditional RSA-FDH replay in the generated-key ROM decomposition has success at most 2.72 times the query budget plus one times the RSA inversion term plus its finite sampling error. -/
theorem solution {n : ℕ} [NeZero n] (m w L p q e T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (epos : 0<e) (hb : 2^w<n) (width : n≤4*2^w)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (other : Word → Word)
    (A : Machine 2) (input coins : Word) :
    let S := strategy (plain (n:=n) m w L other) A input coins
    prob ((Probability.PMF.pi (fun _ : Msg m => Probability.PMF.uniformOfFintype (BitString w))).map
      (fun ys => (forge w e hb perm S (A.time+1) ys).isSome)) (·=true) ≤
      2.72*(A.time+1)*((∑ y : ZMod n, finiteSingle A.time e (2^w) T hb (driver w hb S) (A.time+1) y)/n +
        Fintype.card (Msg m)*(3/4:ℝ)^T) := by
  exact RSAFDHReplayProbability.bound m w L p q e T hp hq hne hn he epos hb width perm other A input coins
