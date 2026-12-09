import Definitions.Def_Foundations_RSAFDHIntervalBudget

open Foundations SigabaNeo Cslib ROM RSAFDHMachineGame FDHMachineStrategy RevealInversion RSAFDHWordDriver RSARevealBounded RSARevealExperiment

/-- At each fixed RSA key and coin tape, adaptive interval FDH replay incurs the factor 2.72 times one plus the signing-query budget and an explicit finite-rejection error. Public hash queries consume none of this budget. -/
theorem solution {n : ℕ} [NeZero n] (m w L p q e T Q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : 2^w<n) (width : n≤4*2^w)
    (perm : Function.Bijective (fun x : ZMod n => x^e))
    (other : Word → Word) (A : Machine 2) (input coins : Word)
    (queries : ∀ hash, (client (plain (n:=n) m w L other) hash A input coins).IsQueryBounded Q) :
    let S := strategy (plain (n:=n) m w L other) A input coins
    (∑ hash, if (forge w e hb perm S (A.time+1) hash).isSome then (1:ℝ) else 0) /
      Fintype.card (Msg m → BitString w) ≤
    2.72*(Q+1)*((∑ y : ZMod n, finiteSingle Q e (2^w) T hb (driver w hb S) (A.time+1) y)/n +
      Fintype.card (Msg m)*(3/4:ℝ)^T) := by
  exact RSAFDHIntervalBudget.inversion m w L p q e T Q hp hq hne hn he hepos hb width perm other A input coins queries
