import Definitions.Def_Foundations_RSARevealBounded

open Foundations Foundations.RSARevealBounded RevealInversion RSARevealRange RSARevealResidues RSARevealExperiment RSARevealMask
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

theorem Foundations.RSARevealBounded.clocked_rsa_advantage (p q e Q b T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : b<n) (hwidth : n≤4*b)
    (A : Strategy I (Z n) (Z n)) (t : ℕ)
    (budget : ∀ (xs : Roots I e (interval b hb)) i v l,
      run A (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t []=some ((i,v),l) →
        (l.map Prod.fst).toFinset.card≤Q) :
    repeated e A t (interval b hb) ≤ 2.72*(Q+1)*
      (((∑ y : Z n, finiteSingle Q e b T hb A t y)/n) + Fintype.card I*(3/4:ℝ)^T) := by
  sorry
