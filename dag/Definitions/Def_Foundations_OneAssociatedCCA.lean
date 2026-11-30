import Definitions.Def_Foundations_OneAssociatedUnion

/-! The two one-time CCA experiments are bounded by one semantic-security
observer gap and two sums of stopped signing-channel experiments. -/
namespace Foundations.OneAssociatedCCA
open Cslib SigabaNeo OneAssociatedGame OneAssociatedUnion RejectionGuess OneAssociatedSemantic

noncomputable def risk (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) (j : ℕ) :=
  (avg (keys p) (fun k => chances p E M k b (A.machine.runOracle A.time (publicWord p)) [] j)).toReal

noncomputable def privacy (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) :=
  (uniformWord p.mac.keyLen).bind fun km => (uniformWord p.cipher.keyLen).bind fun ke =>
    (ProbOracleComp.runWith (Cipher.ssOracle p.cipher E b ke)
      (route p M km (A.machine.runOracle A.time (publicWord p)) []) false).map Prod.fst

def Admitted (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) :=
  ∀ k ∈ (keys p).support, OneAssociatedStop.Domain p E k.1 ∧ OffDomain p M k.2

theorem clock {α : Type} {a : P 2 α} {n : ℕ} (h : a.IsQueryBounded n) :
    OracleComp.IsCostBounded charge a n := by
  induction h with
  | pure a n => exact .pure _ _
  | liftBind u c n _ ih =>
    apply (OracleComp.IsCostBounded.liftBind _ _ _ ih).mono
    rcases u with n|q
    · rfl
    · by_cases h : q.1=0 <;> simp [charge,h]

theorem bad (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (h : Admitted p E M)
    (b : Bool) (A : Machine 2) (n : ℕ)
    (limit : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (publicWord p)) n) :
    prob (game p E M b true A) (fun z => z.2.2=true) ≤ ∑ j ∈ Finset.range n, risk p E M b A j := by
  let a := A.machine.runOracle A.time (publicWord p)
  have le : avg (keys p) (fun k => flag p E M k b a [] false) ≤
      ∑ j ∈ Finset.range n, avg (keys p) (fun k => chances p E M k b a [] j) := by
    rw [← avg_sum]
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hk : k∈(keys p).support
    · exact mul_le_mul_of_nonneg_left (union p E M k (h k hk).1 (h k hk).2 b limit []) zero_le
    · have hz : keys p k=0 := not_ne_iff.mp (by simpa only [PMF.mem_support_iff] using hk)
      simp [hz]
  have fin (j : ℕ) : avg (keys p) (fun k => chances p E M k b a [] j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [← avg_const (keys p) 1]; exact avg_mono _ (fun _ => PMF.coe_le_one _ _))
  have hh := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => fin j)) le
  rw [ENNReal.toReal_sum (fun j _ => fin j)] at hh
  simpa only [prob,game,PMF.toOuterMeasure_bind_apply,risk,a,avg,flag,Machine.runWith,CSKit.flagged] using hh

private theorem triangle (x y z w a b : ℝ) (hx : |x-y| ≤ a) (hw : |w-z| ≤ b) :
    |x-w| ≤ |y-z|+a+b := by
  have h := abs_sub_le x y w
  have h' := abs_sub_le y z w
  rw [abs_sub_comm w z] at hw
  linarith

theorem privacy_eq (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) :
    outputsOne (game p E M b true A) = outputsOne (privacy p E M b A) := by
  have he : (game p E M b true A).map (fun z => (z.1,z.2.1)) = privacy p E M b A :=
    OneAssociatedSemantic.averaged p E M b A
  rw [← he]
  simp only [outputsOne,prob,PMF.toOuterMeasure_map_apply]
  rfl

theorem advantage (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (h : Admitted p E M) (A : Machine 2) :
    let a := A.machine.runOracle A.time (publicWord p)
    (∀ km, (route p M km a []).IsQueryBounded 1) ∧
    (∀ ke b j, (OneAssociatedStop.select p E ke b a [] j).IsQueryBounded 1) ∧
    |outputsOne (real p E M true A) - outputsOne (real p E M false A)| ≤
      |outputsOne (privacy p E M true A) - outputsOne (privacy p E M false A)| +
      (∑ j ∈ Finset.range A.time, risk p E M true A j) +
      (∑ j ∈ Finset.range A.time, risk p E M false A j) := by
  intro a
  refine ⟨fun km => ?_,fun ke b j => ?_,?_⟩
  · simpa only [ite_true] using OneAssociatedSemantic.quota p M km a []
  · simpa only [ite_true] using OneAssociatedStop.quota p E ke b a [] j
  have lim := clock (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (publicWord p)).1
  rw [← privacy_eq p E M true A,← privacy_eq p E M false A]
  exact triangle _ _ _ _ _ _ ((OneAssociatedGame.hop p E M true A).trans (bad p E M h true A A.time lim))
    ((OneAssociatedGame.hop p E M false A).trans (bad p E M h false A A.time lim))

end Foundations.OneAssociatedCCA
