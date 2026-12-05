import Definitions.Def_Foundations_SealedTagOpeningGame

/-! Theorem 9.3, equation 9.15. Decrypt the submitted payload with the
same random pad function that supplied every encryption. Relate this
experiment to the exact online trial sum, including fresh-IV key averaging. -/
namespace Foundations.SealedTagTableSecurity
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature SealedTagTrials SealedTagTableTrials
open SealedTagPosterior SealedTagOpeningGame

noncomputable def experiment (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n t : ℕ)
    (A : Machine 1) (w : W) (D : PMF (F v n)) :=
  D.bind fun f => (A.runWith (fixed p I km f) w []).bind fun z =>
    SealedTagOpeningGame.check p I km v n t z (f (chooseIV v z))

theorem random (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n t : ℕ) (A : Machine 1) (w : W) :
    experiment p I km v n t A w (uniformOfFintype (F v n)) = tableTrial p I km v n t A w := by
  unfold experiment
  rw [final_read]
  let μ := A.runWith (lazyOracle p I km v n) w []
  have eq : μ.bind (fun z => (atIV z.2 (chooseIV v z)).bind (SealedTagOpeningGame.check p I km v n t z)) =
      μ.bind (terminal p I km v n t) := by
    apply bind_congr_on_support
    rintro ⟨word,s⟩ hz
    exact terminal_law _ _ _ _ _ _ _ _ (ProbOracleComp.runWith_invariant _ (Well v n)
      (preserved p I km v n) (A.machine.runOracle A.time w) [] (by simp [Well]) word s hz)
  rw [eq]
  have h := congrArg (fun d : PMF (W × F v n × List Full) =>
    d.bind (fun z => terminal p I km v n t (z.1,z.2.2))) (posterior p I km v n A w)
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,relate,PMF.bind_const] at h
  unfold tableTrial SealedTagTableTrials.table
  rw [PMF.bind_bind]
  exact h.symm

noncomputable def average (p : MAC.Params) (I : Impl MAC.sig) (v n t : ℕ) (A : Machine 1) (w : W)
    (D : PMF (F v n)) := (uniformWord p.keyLen).bind (fun k => experiment p I k v n t A w D)

noncomputable def risk (p : MAC.Params) (I : Impl MAC.sig) (v n t j : ℕ) (A : Machine 1) (w : W) :=
  (uniformWord p.keyLen).bind (fun k => macTrial p I k v n t j A w)

theorem average_bound (p : MAC.Params) (I : Impl MAC.sig) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ k∈(uniformWord p.keyLen).support, ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (quota : ∀ M : Machine 1, WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true)))
    (A : Machine 1) (w : W) :
    (average p I v n t A w (uniformOfFintype (F v n)) true).toReal ≤
      (A.time.choose 2:ℝ)/2^v +
      (∑ j ∈ Finset.range A.time, (risk p I v n t j A w true).toReal) +
      (SealedTagFreshMachine.budget p n t:ℝ)/2^p.secBits := by
  let keys := uniformWord p.keyLen
  let pub := A.runWith (SealedTagIdealAssembly.publicOracle p v t) w []
  let fresh := fun k : W => pub.bind fun z => SealedTagIdealAssembly.fresh p I k v n t z.1 z.2
  let ideal := fun k : W => SealedTagIdealAssembly.ideal p I k v n t A w
  let table := fun k : W => tableTrial p I k v n t A w
  have hop : |((keys.bind table) true).toReal-((keys.bind ideal) true).toReal|≤(A.time.choose 2:ℝ)/2^v := by
    apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
    intro k
    have h := SealedTagTableTrials.risk (read p I k v n) A w (terminal p I k v n t)
    rw [SealedTagTableTrials.uniform] at h
    exact h
  have split : (keys.bind ideal) true =
      (∑ j ∈ Finset.range A.time, risk p I v n t j A w true)+(keys.bind fresh) true := by
    let B := fun k j => macTrial p I k v n t j A w true
    change RejectionGuess.avg keys (fun k => ideal k true) =
      (∑ j ∈ Finset.range A.time, RejectionGuess.avg keys (fun k => B k j))+RejectionGuess.avg keys (fun k => fresh k true)
    rw [← RejectionGuess.avg_sum]
    unfold RejectionGuess.avg
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro k
    by_cases hk : k∈keys.support
    · dsimp only
      rw [← mul_add]
      exact congrArg _ (SealedTagIdealAssembly.independent p I k v n t fits (width k hk) A w)
    · have hz : keys k=0 := not_ne_iff.mp (by simpa only [PMF.mem_support_iff] using hk)
      simp [hz]
  have hbudget : 0≤(SealedTagFreshMachine.budget p n t:ℝ)/2^p.secBits := by positivity
  have fresh_le : ((keys.bind fresh) true).toReal ≤ (SealedTagFreshMachine.budget p n t:ℝ)/2^p.secBits := by
    have comm : keys.bind fresh = pub.bind (fun z => keys.bind (fun k => SealedTagIdealAssembly.fresh p I k v n t z.1 z.2)) := PMF.bind_comm ..
    rw [comm,← PMF.toOuterMeasure_apply_singleton]
    apply GaloisMaskGame.bind_bound _ _ (·=true) _ hbudget
    intro z
    have H := SealedTagIdealAssembly.fresh_bound p I v n t quota z.1 z.2
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2^p.secBits)).mpr
    rw [mul_comm]
    exact H
  have hfin : (∑ j ∈ Finset.range A.time, risk p I v n t j A w true) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => PMF.apply_ne_top _ _)
  rw [split,ENNReal.toReal_add hfin (PMF.apply_ne_top (keys.bind fresh) true),ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top (risk p I v n t j A w) true)] at hop
  have eq : average p I v n t A w (uniformOfFintype (F v n))=keys.bind table := by simp [average,random,keys,table]
  rw [eq]
  linarith [le_abs_self (((keys.bind table) true).toReal-((∑ j ∈ Finset.range A.time,
    (risk p I v n t j A w true).toReal)+((keys.bind fresh) true).toReal))]

end Foundations.SealedTagTableSecurity
