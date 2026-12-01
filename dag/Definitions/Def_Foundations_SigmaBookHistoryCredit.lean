import Definitions.Def_Foundations_SigmaBookRetryMass
import Definitions.Def_Foundations_SigmaSessionCoupling

/-! For each actual native prefix, price the selected session by its
continuation acceptance density. Average over a single original native
execution for all positions; the nomination bits may be correlated. -/
namespace Foundations.SigmaBookHistoryCredit
open SigabaNeo Cslib SigmaBookSnapshot SigmaBookRetryMass FSSavedRun SigmaReplayCutoff
open scoped ENNReal
abbrev Outcome := Cut Q Log W × Option W × (W × Log)
noncomputable def cost (h K : ℕ) (ok : W × Log → Bool) (z : Outcome) : ℝ≥0∞ :=
  match z.1 with
  | .inl _ => 0
  | .inr (q,s,k) => if ok z.2.2 then ENNReal.ofReal (SigmaSessionCoupling.price K (2^h) (total (h:=h) q s k ok)) else 0
theorem accepted (h : ℕ) (q : Q) (s : Log) (k : Continue) (ok : W × Log → Bool) :
    (((after (verifier h) (.inr (q,s,k))).map (fun z => ok z.2.2)) true).toReal=total (h:=h) q s k ok := by
  unfold after verifier
  simp only [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
  change ((((Probability.PMF.uniformOfFintype (Chal h)).map List.ofFn).bind _) true).toReal=_
  rw [PMF.bind_map,Probability.PMF.toReal_uniformOfFintype_bind_apply]
  rfl
theorem mean_event {X : Type} (D : PMF X) (ok : X → Bool) (v : ℝ≥0∞) :
    mean D (fun a => if ok a then v else 0)= (D.map ok true)*v := by
  rw [mean,PMF.map_apply,←ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  cases e : ok a <;> simp [e]
theorem one (h K : ℕ) (bound : K≤2^h) (ok : W × Log → Bool) (u : Cut Q Log W) :
    mean (after (verifier h) u) (cost h K ok)≤2 := by
  cases u with
  | inl v => simp [after,mean_pure,cost]
  | inr f =>
    obtain ⟨q,s,k⟩ := f
    let D := after (verifier h) (.inr (q,s,k))
    let g := total (h:=h) q s k ok
    let p := SigmaSessionCoupling.price K (2^h) g
    have common (z) (hz : z∈D.support) : z.1=Sum.inr (q,s,k) := by
      change z∈((verifier h q s).bind _).support at hz
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨r,_,hr⟩ := hz
      obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      rfl
    apply le_trans (mean_mono D _ (fun z => if ok z.2.2 then ENNReal.ofReal p else 0) (fun z hz => by
      simp [cost,common z hz,p,g])) 
    rw [mean_event]
    have ge := accepted h q s k ok
    change ((D.map (fun z => ok z.2.2)) true).toReal=g at ge
    have eq := congrArg ENNReal.ofReal ge
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))] at eq
    rw [eq,←ENNReal.ofReal_mul (by rw [←ge];exact ENNReal.toReal_nonneg)]
    simpa using ENNReal.ofReal_le_ofReal (price q s k (fun _ => false : Chal h) ok K bound).1
theorem perSession (A : Machine 1) (h : ℕ) (x : W) (j K : ℕ) (bound : K≤2^h) (ok : W × Log → Bool) :
    mean (observed A h x j) (cost h K ok)≤2 := by
  rw [original,mean_bind,←mean_const (cut A h x j) 2]
  exact mean_mono _ _ _ (fun _ _ => one h K bound ok _)
theorem aggregate (A : Machine 1) (h : ℕ) (x : W) (B K : ℕ) (bound : K≤2^h)
    (ok : Fin B → W × Log → Bool) :
    mean (walk (verifier h) (A.machine.runOracle A.time x >>= finish) [])
      (fun hist => ∑ j : Fin B,cost h K (ok j) (observe j.val hist)) ≤ 2*B := by
  let D := walk (verifier h) (A.machine.runOracle A.time x >>= finish) []
  have each (j : Fin B) : mean D (fun hist => cost h K (ok j) (observe j.val hist))≤2 := by
    have r := perSession A h x j.val K bound (ok j)
    simpa only [observed,mean,Probability.PMF.tsum_map_mul,D] using r
  calc
    _ = ∑ j : Fin B,mean D (fun hist => cost h K (ok j) (observe j.val hist)) := by
      unfold mean
      simp_rw [Finset.mul_sum]
      simp only [←tsum_fintype (L:=.unconditional _)]
      apply ENNReal.tsum_comm
    _ ≤ ∑ _ : Fin B,(2:ℝ≥0∞) := Finset.sum_le_sum (fun j _ => each j)
    _ = _ := by simp [mul_comm]
end Foundations.SigmaBookHistoryCredit
