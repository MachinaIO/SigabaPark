import Definitions.Def_Foundations_RSAFDHPairedFinite

open Foundations RSARevealResidues RSAFDHPairedInverter RSAFDHPairedFinite

/-- In the randomized RSA-FDH ROM hybrid with ideal signing bits, uniform RSA challenge inversion by bounded blinding scans loses a factor two plus an explicit sampler error. The bound handles all residues and has no multiplicative loss in the signing or hash query counts. -/
theorem solution {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
    (p q e b T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : b<n) (width : n≤4*b)
    (A : Forger I n) (t : ℕ) :
    rate e b hb A t ≤ 2 * ((∑ y : Z n, trial e b T hb A t y)/n + Fintype.card (I × Bool)*(3/4:ℝ)^T) := by
  classical
  have key := ThresholdRSAThreeResidues.key_law p q e hp hq hne he hn
  have power := (Finite.injective_iff_bijective (f := fun x : Z n => x^e)).mp
    (Function.LeftInverse.injective key.2)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Z n))) (fun x _ =>
    fixed p q e b T hp hq hne hn he hepos hb width A t x)
  have eq := (Equiv.ofBijective _ power).sum_comp (trial e b T hb A t)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul] at hsum
  change (∑ x : Z n, trial e b T hb A t (x^e)) = _ at eq
  have hn' : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  rw [eq] at hsum
  field_simp [hn'.ne']
  nlinarith
