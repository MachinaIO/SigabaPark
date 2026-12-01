import Definitions.Def_Foundations_GaloisUsedVerification

open Foundations SigabaNeo Cslib GaloisPolynomial GaloisLengths GaloisVariableTranscript GaloisConcreteField GaloisBlockQueries GaloisLaneCoupling GaloisUsedVerification

theorem solution (t u : ℕ) (hw : t+u=128) (M : ℕ) (g : Bits → Bits) (l : History t) (z : Try t)
    (ok : Authentic t u hw g l) :
    trial t u hw M (bits.symm (g zeroBits)) l z ↔
      ∃ old a,l.lookup z.1=some (old,a) ∧ old≠z.2.1 ∧ max (blocks old) (blocks z.2.1)≤M ∧ actualTag t u hw g z.1 z.2.1=z.2.2 := by
  exact GaloisUsedVerification.validation t u hw M g l z ok
