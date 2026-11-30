import Definitions.Def_Foundations_RSARevealSampling

open Foundations Foundations.RSARevealSampling RSARevealResidues RSARevealExperiment RevealInversion
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]

theorem solution (p q e Q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e)
    (A : Strategy I (Z n) (Z n)) (t : ℕ) (Y : Finset (Z n)) (hY : 0∉Y)
    (hQ : ∀ (xs : Roots I e Y) i v l, run A (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t [] =
      some ((i,v),l) → (l.map Prod.fst).toFinset.card ≤ Q) :
    repeated e A t Y ≤ 2.72*(Q+1)*((∑ y : Z n, single Q e A t Y y)/(n:ℝ)) := by
  exact Foundations.RSARevealSampling.all_challenges p q e Q hp hq hne hn he hepos A t Y hY hQ
