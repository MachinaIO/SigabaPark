import Definitions.Def_Foundations_BonehFranklin

open Foundations Foundations.BonehFranklin

theorem solution (g : Pairing.Params) (hb : g.Bilinear)
    (hm₁ : ∀ a b : Fin g.q, g.curve.smul a.val (g.curve.smul b.val g.curve.gen) =
      g.curve.smul (a.val*b.val%g.q) g.curve.gen)
    (hm₂ : ∀ a b : Fin g.q, g.smul2 a.val (g.smul2 b.val g.gen2) =
      g.smul2 (a.val*b.val%g.q) g.gen2)
    (period : ∀ n, g.pow g.gtGen n = g.pow g.gtGen (n%g.q))
    (i a b : Fin g.q) :
    g.pair (g.curve.smul a.val (g.curve.smul i.val g.curve.gen)) (g.smul2 b.val g.gen2) =
    g.pair (g.curve.smul i.val g.curve.gen) (g.smul2 b.val (g.smul2 a.val g.gen2)) := by
  have hq : 0 < g.q := Nat.zero_lt_of_lt i.isLt
  rw [hm₁,hm₂,hb ⟨_,Nat.mod_lt _ hq⟩ b,hb i ⟨_,Nat.mod_lt _ hq⟩]
  simp only
  rw [period ((a.val*i.val%g.q)*b.val),period (i.val*(b.val*a.val%g.q))]
  simp only [Nat.mod_mul_mod,Nat.mul_mod_mod]
  ring_nf
