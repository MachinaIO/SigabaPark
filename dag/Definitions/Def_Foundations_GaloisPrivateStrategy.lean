import Definitions.Def_Foundations_GaloisBlockPrivacy

/-! Share a private sampled strategy across every encryption and the final
decision. The resulting single block-cipher observer has the same query
bound for every private strategy and either real or ideal primitive. -/
namespace Foundations.GaloisPrivateStrategy
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries GaloisPRFObserver
open GaloisBlockIntegrity (permutations keyed)

noncomputable def mix {S : Type} (coins : ProbComp S) (a : S → Program Bool) : Program Bool := do
  let s ← ProbOracleComp.sample coins
  a s

theorem calls {S : Type} (coins : ProbComp S) (a : S → Program Bool) (n : ℕ)
    (hq : ∀ s, (a s).IsQueryBounded n) : (mix coins a).IsQueryBounded n := by
  simpa only [mix,Nat.zero_add] using OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample coins) hq

theorem law {S : Type} (coins : ProbComp S) (a : S → Program Bool) (D : PMF (Bits → Bits)) :
    D.bind (fun f => run f (mix coins a)) = (ProbComp.eval coins).bind (fun s => D.bind (fun f => run f (a s))) := by
  simp only [mix,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,monad_bind_eq_bind]
  exact PMF.bind_comm ..

noncomputable def ci {S : Type} {L : ℕ} (coins : ProbComp S) (B Q : ℕ) (ask : S → Ask L) (send : S → Submit)
    (D : PMF (Bits → Bits)) := (ProbComp.eval coins).bind (fun s => realGame D B Q (ask s) (send s))

theorem ci_law {S : Type} {L : ℕ} (coins : ProbComp S) (B Q : ℕ) (ask : S → Ask L) (send : S → Submit)
    (D : PMF (Bits → Bits)) :
    ci coins B Q ask send D = D.bind (fun f => run f (mix coins (fun s => observer B (ask s) (send s) Q []))) := by
  rw [law]
  unfold ci
  apply congrArg (PMF.bind _)
  funext s
  simp only [realGame,run_law,GaloisSingleTable.play]

theorem integrity {S : Type} {L : ℕ} (coins : ProbComp S) (B Q : ℕ) (ask : S → Ask L) (send : S → Submit)
    (s k : ℕ) (I : Impl BlockCipher.sig) :
    let D := keyed s k I
    let a := mix coins (fun x => observer B (ask x) (send x) Q [])
    let N := Q*(L+2)+2
    a.IsQueryBounded N ∧ prob (ci coins B Q ask send D) (·=true) ≤
      |observed D a-observed permutations a|+(N.choose 2 : ℝ)/2^128+((B+1 : ℕ) : ℝ)/2^128 := by
  intro D a N
  have hq : a.IsQueryBounded N := calls coins _ _ (fun x => GaloisPRFObserver.calls B Q (ask x) (send x) [])
  refine ⟨hq,?_⟩
  let U := uniformOfFintype (PRF.Funs 128 128)
  have random : observed U a ≤ ((B+1 : ℕ) : ℝ)/2^128 := by
    change prob (U.bind (fun f => run f (mix coins _))) _ ≤ _
    rw [← ci_law]
    apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
    intro x
    exact GaloisSingleTable.bound B Q _ _
  have h := GaloisBlockIntegrity.switching a N hq
  rw [ci_law]
  change observed D a ≤ _
  have e := le_abs_self (observed D a-observed permutations a)
  have e' := le_abs_self (observed permutations a-observed U a)
  change |observed permutations a-observed U a|≤_ at h
  linarith

noncomputable def lr {S : Type} {L : ℕ} (coins : ProbComp S) (Q : ℕ) (ask : S → GaloisBlockPrivacy.Ask L)
    (test : S → GaloisBlockPrivacy.Test) (D : PMF (Bits → Bits)) (b : Bool) :=
  (ProbComp.eval coins).bind (fun x => (D.bind (GaloisTablePrivacy.play b Q (GaloisBlockPrivacy.askLaw (ask x)))).bind
    (fun z => ProbComp.eval (test x z)))

theorem privacy {S : Type} {L : ℕ} (coins : ProbComp S) (Q : ℕ) (ask : S → GaloisBlockPrivacy.Ask L)
    (test : S → GaloisBlockPrivacy.Test) (s k : ℕ) (I : Impl BlockCipher.sig) :
    let D := keyed s k I
    let a := fun b => mix coins (fun x => GaloisBlockPrivacy.observer (ask x) (test x) b Q [])
    let N := Q*(L+2)
    (∀ b, (a b).IsQueryBounded N) ∧
    |prob (lr coins Q ask test D true) (·=true)-prob (lr coins Q ask test D false) (·=true)| ≤
      |observed D (a true)-observed permutations (a true)| + 2*((N.choose 2 : ℝ)/2^128) +
      |observed D (a false)-observed permutations (a false)| := by
  intro D a N
  have hq (b : Bool) : (a b).IsQueryBounded N := calls coins _ _ (fun x => GaloisBlockPrivacy.calls (ask x) (test x) b Q [])
  refine ⟨hq,?_⟩
  have e (F : PMF (Bits → Bits)) (b : Bool) : observed F (a b) = prob (lr coins Q ask test F b) (·=true) := by
    unfold observed a
    rw [law]
    simp only [lr,GaloisBlockPrivacy.run_law,GaloisTablePrivacy.play,PMF.bind_bind]
  let U := uniformOfFintype (PRF.Funs 128 128)
  have equal : observed U (a true)=observed U (a false) := by
    rw [e,e]
    simp only [lr,U,GaloisTablePrivacy.ideal]
  rw [← e,← e]
  have sw (b : Bool) : |observed permutations (a b)-observed U (a b)| ≤ (N.choose 2 : ℝ)/2^128 :=
    GaloisBlockIntegrity.switching _ _ (hq b)
  have x := abs_sub_le (observed D (a true)) (observed permutations (a true)) (observed D (a false))
  have y := abs_sub_le (observed permutations (a true)) (observed U (a true)) (observed D (a false))
  have z := abs_sub_le (observed U (a false)) (observed permutations (a false)) (observed D (a false))
  have w := sw false
  have u := sw true
  rw [equal] at y u
  rw [abs_sub_comm] at w
  rw [abs_sub_comm (observed permutations (a false)) (observed D (a false))] at z
  linarith

end Foundations.GaloisPrivateStrategy
