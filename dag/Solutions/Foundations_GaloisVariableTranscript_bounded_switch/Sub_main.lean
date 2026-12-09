import Definitions.Def_Foundations_GaloisVariableTranscript

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField GaloisHashedIV GaloisPrefixBound GaloisBlockQueries GaloisAdaptiveDomains
open GaloisPRFObserver (Program lift run observed)
open Foundations.GaloisVariableTranscript

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L)
    (test : History t → ProbComp Bool) (q s k : ℕ) (I : Impl BlockCipher.sig) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := program u hw ask test q []
    let N := q*(L+2)
    a.IsQueryBounded N ∧
    |success u hw ask test q D-success u hw ask test q (uniformOfFintype (Bits → Bits))| ≤
    |observed D a-observed GaloisBlockIntegrity.permutations a| + (N.choose 2:ℝ)/2^128 := by
  exact GaloisVariableTranscript.switch u hw ask test q s k I
