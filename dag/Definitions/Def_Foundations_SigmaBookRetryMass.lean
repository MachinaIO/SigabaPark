import Definitions.Def_Foundations_SigmaBookSnapshot
import Definitions.Def_Foundations_SigmaBookReplayFiber
import CslibFrontier.Probability.PMF.Expect

/-! Compute the actual selected-retry probability from a saved verifier
query. Conditional on the challenge, the continuation still includes every
later private transition coin and every later verifier answer. -/
namespace Foundations.SigmaBookRetryMass
open SigabaNeo Cslib SigmaBookSnapshot SigmaSchedule FSSavedRun
abbrev Chal (h : ℕ) := Fin h → Bool
abbrev Continue := W → Split.Prog Q W W
noncomputable def run (h : ℕ) (q : Q) (s : Log) (k : Continue) (c : Chal h) :=
  ProbOracleComp.runWith (verifier h) (k (List.ofFn c)) (s++[(q.2,List.ofFn c)])
noncomputable def rate {h : ℕ} (q : Q) (s : Log) (k : Continue) (ok : W × Log → Bool) (c : Chal h) :=
  (((run h q s k c).map ok) true).toReal
noncomputable def total {h : ℕ} (q : Q) (s : Log) (k : Continue) (ok : W × Log → Bool) := avg (rate (h:=h) q s k ok)
noncomputable def trial {h : ℕ} (q : Q) (s : Log) (k : Continue) (old : Chal h) (ok : W × Log → Bool) :=
  (after (verifier h) (.inr (q,s,k))).map fun z => decide (z.2.1≠some (List.ofFn old)) && ok z.2.2
theorem mass {h : ℕ} (q : Q) (s : Log) (k : Continue) (old : Chal h) (ok : W × Log → Bool) :
    ((trial q s k old ok) true).toReal =
      avg (fun c => if c=old then 0 else rate q s k ok c) := by
  unfold trial after verifier
  simp only [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
  change ((((Probability.PMF.uniformOfFintype (Chal h)).map List.ofFn).bind _) true).toReal=_
  rw [PMF.bind_map,Probability.PMF.toReal_uniformOfFintype_bind_apply]
  apply avg_congr
  intro c
  by_cases eq : c=old
  · subst c
    simp [PMF.map_const,Function.const_def,PMF.pure_apply]
    exact (congrArg ENNReal.toReal (PMF.pure_apply_of_ne false true (by decide))).trans ENNReal.toReal_zero
  · have ne : List.ofFn c≠List.ofFn old := fun e => eq (List.ofFn_injective e)
    simp [eq,ne,rate,run,verifier]
    rfl
theorem price {h : ℕ} (q : Q) (s : Log) (k : Continue) (old : Chal h) (ok : W × Log → Bool)
    (K : ℕ) (bound : K≤2^h) :
    let g := total (h:=h) q s k ok
    let v := SigmaSessionCoupling.price K (2^h) g
    g*v≤2 ∧ ((K:ℝ)≤v ∨ 1≤((trial q s k old ok) true).toReal*v) := by
  intro g v
  apply (SigmaSessionCoupling.prices K _ bound (by positivity) g _ ?_ ?_).2
  · exact Finset.expect_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  · rw [mass]
    let f := rate (h:=h) q s k ok
    have point (c : Chal h) : f c ≤ (if c=old then 0 else f c)+(if c=old then 1 else 0) := by
      by_cases eq : c=old
      · simp only [eq,ite_true,zero_add]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using PMF.coe_le_one ((run h q s k old).map ok) true)
      · simp [eq]
    have H := Finset.expect_le_expect (s:=Finset.univ) (fun c _ => point c)
    rw [Finset.expect_add_distrib] at H
    have singleton := avg_mem ({old}:Finset (Chal h)) (1:ℝ)
    simp only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one,mul_one] at singleton
    have card : Fintype.card (Chal h)=2^h := by simp [Chal]
    change g ≤ avg _ + avg _ at H
    rw [singleton,card,Nat.cast_pow,Nat.cast_ofNat] at H
    dsimp only [f] at H
    push_cast
    linarith
end Foundations.SigmaBookRetryMass
