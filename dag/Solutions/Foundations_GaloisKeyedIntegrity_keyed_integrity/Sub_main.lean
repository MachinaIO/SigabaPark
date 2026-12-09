import Definitions.Def_Foundations_GaloisKeyedIntegrity

open Foundations
open Cslib SigabaNeo GaloisBlockQueries GaloisPRFObserver Probability.PMF
open Foundations.GaloisKeyedIntegrity

theorem solution (s k : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (FeistelThreeGame.params s k 128) I)
    {L : ℕ} (B Q : ℕ) (ask : Ask L) (submit : Submit) :
    let a := observer B ask submit Q []
    (∀ (key : BitString k) (x : Bits),
      PRF.eval (FeistelThreeGame.params s k 128) I (PRF.funWord key) (PRF.funWord x) =
        PMF.pure (PRF.funWord (FeistelThreeGame.round s k 128 I key x))) ∧
    a.IsQueryBounded (Q*(L+2)+2) ∧
    prob (realGame (family s k I) B Q ask submit) (·=true) ≤
      |observed (family s k I) a - observed (uniformOfFintype (PRF.Funs 128 128)) a| +
        ((B+1 : ℕ) : ℝ)/2^128 := by
  exact GaloisKeyedIntegrity.security s k I hf B Q ask submit
