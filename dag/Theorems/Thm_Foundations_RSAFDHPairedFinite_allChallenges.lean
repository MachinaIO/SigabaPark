import Definitions.Def_Foundations_RSAFDHPairedFinite

open Foundations RSARevealResidues RSAFDHPairedInverter RSAFDHPairedFinite

/-- In the randomized RSA-FDH ROM hybrid with ideal signing bits, uniform RSA challenge inversion by bounded blinding scans loses a factor two plus an explicit sampler error. The bound handles all residues and has no multiplicative loss in the signing or hash query counts. -/
theorem Foundations.RSAFDHPairedFinite.allChallenges {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
    (p q e b T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : b<n) (width : n≤4*b)
    (A : Forger I n) (t : ℕ) :
    rate e b hb A t ≤ 2 * ((∑ y : Z n, trial e b T hb A t y)/n + Fintype.card (I × Bool)*(3/4:ℝ)^T) := by sorry
