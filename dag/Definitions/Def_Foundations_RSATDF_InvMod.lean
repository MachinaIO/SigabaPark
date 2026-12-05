import Definitions.Def_Foundations_RSATDF_Sampler

/-!
# The modular-inverse obligation of the RSA trapdoor machines

The key generator of the RSA trapdoor function (`Foundations.RSATDF.machines_of_primality`) must
test `gcd(e, p − 1) = 1` and compute the trapdoor `d = e⁻¹ mod φ(n)`, `φ(n) = (p − 1)(q − 1)`.
The arithmetic kit `Def_Foundations_ModArith` has `+`, `·` and powers modulo a word but no
inverse; `InvModProg` states the missing piece (extended Euclid as a coin-free tape program,
polynomial in the width), so that `machines_of_primality` splits into this arithmetic obligation
(`Foundations.RSATDF.inv_mod_prog`) and the machine assembly
(`Foundations.RSATDF.machines_of_progs`).

`InvModProg`: for every width `W`, a coin-free program on at most `C` tapes that, started with
`a` and `N` (`1 < N`, both below `2^W`, `W` bits little-endian) on two distinct tapes and blank tapes
elsewhere, leaves `[decide (Nat.Coprime a N)]` on a flag tape and, when `a` and `N` are coprime,
a `W`-bit word `u` with `u · a ≡ 1 (mod N)` on a result tape; time bound, length bound and size
at most `C (W + 1)^d`.
-/

namespace Foundations

namespace RSATDF

open SigabaNeo.Tape SigabaNeo.Lattices.Algo in
/-- **A modular-inverse (and coprimality) tape program, polynomial in the width.** -/
def InvModProg : Prop :=
  ∃ C d : ℕ, ∀ W : ℕ, ∃ (k : ℕ) (P : Prog k) (i₁ i₂ f o : Fin k), k ≤ C ∧ i₁ ≠ i₂ ∧ P.WF ∧
    P.CoinFree ∧
    (∀ a N, a < 2 ^ W → N < 2 ^ W → 1 < N →
      Prog.run P (Function.update (inputStore i₁ (toBits W a)) i₂ (toBits W N)) f =
          [decide (Nat.Coprime a N)] ∧
        (Nat.Coprime a N →
          (Prog.run P (Function.update (inputStore i₁ (toBits W a)) i₂ (toBits W N)) o).length = W ∧
          val (Prog.run P (Function.update (inputStore i₁ (toBits W a)) i₂ (toBits W N)) o) * a %
            N = 1)) ∧
    Prog.timeBound P W + Prog.lenBound P W + P.size ≤ C * (W + 1) ^ d

end RSATDF

end Foundations
