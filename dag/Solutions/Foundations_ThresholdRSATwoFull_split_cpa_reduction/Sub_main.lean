import Definitions.Def_Foundations_ThresholdRSATwoFull

open Foundations.ThresholdRSATwoFull Foundations.ThresholdRSAThreeResidues Cslib

theorem solution {n : ℕ} [NeZero n] (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (he : e.Coprime ((p-1)*(q-1))) (hn : n=p*q)
    {Msg Ct : Type} (body : ZMod n → Msg → ProbComp Ct) (i : Fin 2) (A : Adv n Msg Ct) :
    let d := inverseExp p q e
    (∀ (x : ZMod n) (u : ℤ), combine2 e (x^e) (fun j => response2 (x^e) (key d u j))=x) ∧
    ∀ b, |real i e d body A b - ordinary i e body A b| ≤ (d:ℝ)/n^2 := by
  exact ⟨fun x u => correct p q e hp hq hpq he hn x u,cpa p q e hp hq hpq he hn i body A⟩
