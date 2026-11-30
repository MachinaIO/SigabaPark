import Definitions.Def_Foundations_GenericLogLazy
import CslibFrontier.Crypto.Computational.DiscreteLog.PohligHellman

open Cslib.Crypto

theorem solution {G : Type} [Group G] (g : G) (n x : ℕ)
    (hg : orderOf g = n) (hn : 0 < n) (hx : x < n) :
    (∀ D p : ℕ, p.Prime → D*p ∣ n →
      orderOf (g^(n/p)) = p ∧ ∃! t : Fin p,
        (g^x * g^(n-x%D))^(n/(D*p)) = (g^(n/p))^(t:ℕ) ∧
        x%(D*p) = x%D + D*(t:ℕ)) ∧
    (∀ (qs : List ℕ), qs.Pairwise Nat.Coprime → qs.prod = n →
      ∀ y < n, (∀ r ∈ qs, (g^(n/r))^y = (g^x)^(n/r)) → y = x) := by
  constructor
  · intro D p hp hDp
    have hpn : p ∣ n := (dvd_mul_left p D).trans hDp
    have ord := orderOf_pow_orderOf_div (x := g) (n := p) (by omega) (by simpa [hg] using hpn)
    refine ⟨by simpa [hg] using ord, ⟨x/D%p, Nat.mod_lt _ hp.pos⟩, ⟨?_, Nat.mod_mul⟩, ?_⟩
    · exact (pohligHellman_step g hg hn hDp x _ (Nat.mod_lt _ hp.pos)).2 rfl
    · intro t ht
      exact Fin.ext ((pohligHellman_step g hg hn hDp x t t.isLt).1 ht.1)
  · intro qs hc hprod y hy hsol
    have he := pohligHellman_crt_modEq g (g^x) hg hn hc hprod rfl (fun _ => y) hsol
      (y := y) (fun _ _ => Nat.ModEq.refl _)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using he
