import Definitions.Def_Foundations_RSAFDHPairedBound

open Foundations RevealInversion RSARevealResidues RSAFDHBranch RSAFDHPairedInverter RSARevealExperiment RSAFDHPairedBound

/-- In the ideal signing-bit hybrid of randomized RSA-FDH in the ROM, the average honest forgery count is at most twice the public inversion count on the corresponding restricted blinding tables for each unit challenge. The exact reindexing preserves uniform table weights, and the bound is independent of all query counts. -/
theorem solution {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
    (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (A : Forger I n) (t : ℕ)
    (r : (Z n)ˣ) (Y : Finset (Z n)) (hY : 0∉Y) :
    (∑ xs : Roots (I × Bool) e Y, ∑ bits, honest e A t xs.val bits) ≤
      2 * ∑ bits : I → Bool, ∑ z : Blinders e Y ((r:Z n)^e) (mark bits),
        RSAFDHPairedBound.score e A t bits ((r:Z n)^e) z.val := by
  exact counted p q e hp hq hne hn he hepos A t r Y hY
