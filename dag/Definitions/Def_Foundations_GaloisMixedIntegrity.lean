import Definitions.Def_Foundations_GaloisTerminalProbe

/-! Full adaptive terminal verification on a fresh or previously used IV.
The extra probe is chosen after the attempted forgery has been determined.
The nonce discipline is checked on the extended ideal encryption schedule. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisMixedIntegrity
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField GaloisBlockQueries
open GaloisHashedIV GaloisVariableTranscript GaloisLaneCoupling GaloisLaneSecurity GaloisUsedVerification
open GaloisLaneRisk GaloisShortLane GaloisTerminalProbe
open GaloisPRFObserver (observed)
abbrev Pair (t : ℕ) := (Bits → Bits) × History t
noncomputable def joint {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (Q : ℕ) (D : PMF (Bits → Bits)) :=
  D.bind fun g => (full ask (actual t u hw g) Q []).map (g,·)
def wins {t : ℕ} (u : ℕ) (hw : t+u=128) (M : ℕ) (send : History t → Try t) (z : Pair t) : Prop :=
  let sub := send z.2
  allowed M z.2 sub ∧ actualTag t u hw z.1 sub.1 sub.2.1=sub.2.2

theorem reduction {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t)
    (fill : History t → NonceBytes) (Q M : ℕ) (pos : 1≤M) (D : PMF (Bits → Bits)) :
    prob (joint u hw ask Q D) (wins u hw M send) ≤
      GaloisUsedBlock.experiment u hw (augment Q ask send fill) (fun l => send l.tail) (Q+1) M D := by
  classical
  let t₂ := fun z : Pair t =>
    let v := (choose (L:=L) send fill z.2).1
    let y := output t u hw z.1 v (send z.2).2.1
    decide (GaloisUsedBlock.accept t u hw M z.1 ((v,y)::z.2) (send z.2))
  have eq : GaloisUsedBlock.experiment u hw (augment Q ask send fill) (fun l => send l.tail) (Q+1) M D =
      prob ((joint u hw ask Q D).map t₂) (·=true) := by
    unfold GaloisUsedBlock.experiment joint
    simp only [PMF.map_bind,PMF.map_comp]
    congr 1
    apply congrArg (PMF.bind D)
    funext g
    rw [append_round Q Q ask send fill _ [] (by simp),PMF.map_bind]
    rw [← PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext l
    simp only [actual,PMF.pure_map,List.tail_cons,t₂,Function.comp_def,output,choose]
    rfl
  rw [eq]
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((joint u hw ask Q D).toOuterMeasure.mono ?_)
  rintro ⟨g,l⟩ ok
  change decide _=true
  exact decide_eq_true (cover (L:=L) u hw g send fill M pos l ok)

theorem integrity {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t)
    (fill : History t → NonceBytes) (Q B M s k : ℕ) (I : Impl BlockCipher.sig) (pos : 1≤M)
    (admit : ∀ l∈(full (augment Q ask send fill) (ideal t u hw) (Q+1) []).support,
      (names l).Nodup ∧ (∀ v∈names l,ValidMixed B v) ∧ l.length≤Q+1) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := GaloisUsedBlock.observer u hw (augment Q ask send fill) (fun l => send l.tail) (Q+1) M
    let N := 1+(Q+1)*(L+2)
    a.IsQueryBounded N ∧ prob (joint u hw ask Q D) (wins u hw M send) ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+(N.choose 2:ℝ)/2^128+
      ((Q+2).choose 2:ℝ)*rate B+((M+1:ℕ):ℝ)/2^t := by
  intro D a N
  obtain ⟨quota,bound⟩ := GaloisUsedBlock.integrity u hw (augment Q ask send fill) (fun l => send l.tail) (Q+1) B M s k I admit
  exact ⟨quota,(reduction u hw ask send fill Q M pos D).trans bound⟩

end Foundations.GaloisMixedIntegrity
