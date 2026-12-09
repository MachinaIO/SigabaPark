import Definitions.Def_Foundations_ThresholdRSAThreeFullCPA

open Foundations.ThresholdRSAThreeResidues Cslib

theorem solution {n : ℕ} [NeZero n] (p q e : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) (he : e.Coprime ((p-1)*(q-1))) (hn : n=p*q)
    {Msg Ct : Type} (encryptBody : ZMod n → Msg → ProbComp Ct) (i : Fin 3) (A : AType n Msg Ct) :
    let d := inverseExp p q e
    (∀ (u v : ℤ) (x : ZMod n) (j k : Fin 3), j≠k →
      recoverShare e (x^e) j k (respond (x^e) (Foundations.ThresholdRSAThree.keys d u v j))
        (respond (x^e) (Foundations.ThresholdRSAThree.keys d u v k)) = x) ∧
    |(realGame i e d encryptBody A false-realGame i e d encryptBody A true) -
      (reducedGame i e encryptBody A false-reducedGame i e encryptBody A true)| ≤ 2*((d:ℝ)/n^2) := by
  obtain ⟨hd,hr⟩ := key_law p q e hp hq hpq he hn
  refine ⟨fun u v x j k hj => (recover_all p q e hp hq hn hd (x^e) u v j k hj).trans (hr x),?_⟩
  have h₀ := bit_error i e _ encryptBody hr A false
  have h₁ := bit_error i e _ encryptBody hr A true
  rw [abs_le] at h₀ h₁ ⊢
  constructor <;> linarith
