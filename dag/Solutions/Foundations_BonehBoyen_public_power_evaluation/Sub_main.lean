import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem solution {F G : Type} [Field F] [AddCommGroup G] [Module F G] (m a : F) (g : G) (cs : List F) :
    (divideAt m cs).1 = evalPoly m cs ∧
    (divideAt m cs).2.length = cs.length-1 ∧
    combine (divideAt m cs).2 ((List.range (cs.length-1)).map (fun i => a^i • g)) =
      quotientEval a m cs • g := by
  have divs : ∀ l : List F, (divideAt m l).1 = evalPoly m l ∧
      (divideAt m l).2.length = l.length-1 ∧
      evalPoly a (divideAt m l).2 = quotientEval a m l := by
    intro l
    induction l with
    | nil => simp [divideAt,evalPoly,quotientEval]
    | cons c l ih =>
      cases l with
      | nil => simp [divideAt,evalPoly,quotientEval]
      | cons k l =>
        simp only [divideAt,List.length_cons,evalPoly,quotientEval] at ih ⊢
        exact ⟨by rw [ih.1],by omega,by rw [ih.1,ih.2.2]⟩
  have ev : ∀ (l : List F) (b : ℕ),
      combine l ((List.range l.length).map (fun i => a^(b+i) • g)) =
        (a^b * evalPoly a l) • g := by
    intro l
    induction l with
    | nil => intro b; simp [combine,evalPoly]
    | cons c l ih =>
      intro b
      rw [List.length_cons,List.range_succ_eq_map,List.map_cons, List.map_map,combine]
      have he : (fun i : ℕ => a^(b+i) • g) ∘ Nat.succ = fun i => a^(b+1+i) • g := by
        funext i
        rw [Function.comp_apply,show b+i.succ = b+1+i by omega]
      rw [he,ih]
      simp only [Nat.add_zero,evalPoly,pow_succ,smul_smul,← add_smul]
      congr 1
      ring
  obtain ⟨h₁,h₂,h₃⟩ := divs cs
  refine ⟨h₁,h₂,?_⟩
  simpa [h₂,h₃] using ev (divideAt m cs).2 0
