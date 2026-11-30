import Definitions.Def_Foundations_RSAFDHWordDriver

open Foundations Cslib RSARevealRange RSARevealExperiment RevealInversion RSAFDHWordDriver RSARevealBounded

/-- In the eager ROM at fixed public parameters and adversary coins, the success probability of adaptive RSA-FDH signing-table forgery is bounded by the public repeated-RSA inverter with factor 2.72(Q+1) and finite-sampling error |I|(3/4)^T. -/
theorem Foundations.RSAFDHWordDriver.boundedInversion {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
    (p q e w Q T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : 2^w<n) (width : n≤4*2^w)
    (perm : Function.Bijective (fun x : ZMod n => x^e))
    (A : Strategy I (ZMod n) (BitString w)) (t : ℕ)
    (budget : ∀ hash i v l, run A hash (fun j => some (((RSAFDHRangeROM.table w e hb perm).symm hash).val j)) t [] =
      some ((i,v),l) → (l.map Prod.fst).toFinset.card ≤ Q) :
    (∑ hash, if (forge w e hb perm A t hash).isSome then (1:ℝ) else 0) / Fintype.card (I → BitString w) ≤
      2.72*(Q+1)*((∑ y : ZMod n, finiteSingle Q e (2^w) T hb (driver w hb A) t y)/n +
        Fintype.card I*(3/4:ℝ)^T) := by sorry
