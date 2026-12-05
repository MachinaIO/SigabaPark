import Definitions.Def_Foundations_NonceCBCHybrids

namespace Foundations.NonceCBCBirthday
open SigabaNeo Cslib CBC OTP
open scoped ENNReal

theorem chain {n : ℕ} : ∀ (ms ks : List (Blk n)),
    ((Probability.PMF.uniformOfFintype (Blk n)).bind fun iv =>
      (CTR.blocksU n ms.length).map (iv, ·)).toOuterMeasure
      {p : Blk n × List (Blk n) | ¬ goodChain ks p.1 ms p.2} ≤
    ((ms.length * ks.length + ms.length.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹
  | [], ks => by
    simp only [goodChain, not_true_eq_false, Set.ofPred_false, MeasureTheory.measure_empty]
    exact zero_le
  | m :: ms, ks => by
    classical
    rw [List.length_cons]
    set C : ℝ≥0∞ := ((ms.length * (ks.length + 1) + ms.length.choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹
    refine le_trans (Probability.PMF.toOuterMeasure_bind_le_add _ _ {iv | iv + m ∈ ks} _ C
      fun iv _ hiv => ?_) ?_
    · rw [CTR.blocksU, PMF.map_bind]
      have hih := chain ms ((iv + m) :: ks)
      have hle :
          ((Probability.PMF.uniformOfFintype (Blk n)).bind fun u =>
            ((CTR.blocksU n ms.length).map (u :: ·)).map (iv, ·)).toOuterMeasure
            {p : Blk n × List (Blk n) | ¬ goodChain ks p.1 (m :: ms) p.2} ≤
          ((Probability.PMF.uniformOfFintype (Blk n)).bind fun u =>
            (CTR.blocksU n ms.length).map (u, ·)).toOuterMeasure
            {p : Blk n × List (Blk n) | ¬ goodChain ((iv + m) :: ks) p.1 ms p.2} := by
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
        refine tsum_le_tsum fun u => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        refine MeasureTheory.measure_mono fun us hus => ?_
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, goodChain] at hus ⊢
        exact fun h => hus ⟨hiv, h⟩
      refine hle.trans (le_of_le_of_eq hih ?_)
      simp only [C, List.length_cons]
    · calc (Probability.PMF.uniformOfFintype (Blk n)).toOuterMeasure {iv | iv + m ∈ ks} + C
          ≤ (ks.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ + C := add_le_add (uniform_add_mem_le ks m) le_rfl
        _ ≤ (((ms.length + 1) * ks.length + (ms.length + 1).choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
            simp only [C, ← add_mul]
            gcongr
            norm_cast
            rw [Nat.choose_succ_succ' ms.length 1,Nat.choose_one_right]
            nlinarith


private theorem choose_add (a c : ℕ) :
    (a+c).choose 2=a.choose 2+c.choose 2+a*c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show a+(c+1)=a+c+1 by omega,Nat.choose_succ_succ' (a+c) 1,
      Nat.choose_succ_succ' c 1,Nat.choose_one_right,Nat.choose_one_right,ih,Nat.mul_succ]
    norm_num only at *
    omega

private theorem batch {ι σ α : Type} {spec : ι → Type}
    (O : (i : ι) → StateT σ PMF (spec i)) (bad : σ → Prop)
    (cost : ι → ℕ) (size : σ → ℕ) (δ : ℝ≥0∞)
    (step : ∀ i s, ¬bad s → (O i s).toOuterMeasure {x | bad x.2} ≤
      ((cost i*size s+(cost i).choose 2 : ℕ) : ℝ≥0∞)*δ)
    (grow : ∀ i s, ¬bad s → ∀ x∈(O i s).support, ¬bad x.2 → size x.2 ≤ size s+cost i)
    {P : OracleComp spec α} {K : ℕ} (h : OracleComp.IsCostBounded cost P K)
    (s : σ) (hs : ¬bad s) :
    ((OracleComp.interpret O P).run s).toOuterMeasure {x | bad x.2} ≤
      ((K*size s+K.choose 2 : ℕ) : ℝ≥0∞)*δ := by
  induction h generalizing s with
  | pure a K =>
    simp only [OracleComp.run_interpret_pure,Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply,ite_eq_right (show (a,s) ∉ {x : α × σ | bad x.2} from hs)]
    exact zero_le
  | liftBind i cont a _ ih =>
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,Probability.PMF.monad_bind_eq_bind]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {x | bad x.2} _
      (((a*(size s+cost i)+a.choose 2 : ℕ) : ℝ≥0∞)*δ) ?_).trans ?_
    · intro x hx hgood
      exact (ih x.1 x.2 hgood).trans (by gcongr;exact grow i s hs x hx hgood)
    · refine (add_le_add (step i s hs) le_rfl).trans (le_of_eq ?_)
      rw [←add_mul,←Nat.cast_add,choose_add]
      congr 2
      ring

theorem fresh (p : Cipher.Params) (n ℓ : ℕ) (b : Bool)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg ≤ ℓ) {α : Type}
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) {K : ℕ}
    (hK : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => ℓ)) P K) :
    (ProbOracleComp.runWith (freshQ p n b) P ([], false)).toOuterMeasure {x | x.2.2 = true} ≤
      (K.choose 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  let O := OracleComp.sumHandler (fun j => StateT.lift (m := PMF) (σ := FS n) (ProbComp.unifOracle j)) (freshQ p n b)
  have key := batch O (fun s : FS n => s.2=true) (Sum.elim (fun _ => 0) (fun _ => ℓ))
    (fun s => s.1.length) ((2 : ℝ≥0∞)^n)⁻¹ (fun q s hs => ?_) (fun q s hs x hx hg => ?_) hK ([],false) (by simp)
  · simpa [O,ProbOracleComp.runWith,OracleComp.runWith] using key
  · cases q with
    | inl j =>
      change ((ProbComp.unifOracle j).map (·,s)).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      simpa [hs,Set.preimage] using (le_refl (0 : ℝ≥0∞))
    | inr q =>
      change (freshQ p n b q s).toOuterMeasure _ ≤ _
      have hs0 : s.2 = false := by simpa using hs
      rcases hq : CPACipher.lorPair p b q.2 with _ | msg
      · rw [freshQ_none p n b q hq]
        refine (le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_)).trans zero_le
        refine Set.disjoint_left.mpr fun y hy hbad => ?_
        rw [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        simp [hs0] at hbad
      · rw [freshQ_some p n b q msg hq, PMF.toOuterMeasure_map_apply]
        have hvm : (toBlocks n msg).length ≤ ℓ := by
          rw [length_toBlocks]; exact hv msg (CTR.isMsg_of_lorPair hq)
        refine le_trans (PMF.toOuterMeasure_mono _ ?_) ((chain (toBlocks n msg)
          (s.1.map Prod.fst)).trans ?_)
        · rintro ⟨iv, us⟩ ⟨hflag, hr⟩
          have hl := length_of_mem_iv_blocksU hr
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, hs0, Bool.false_or] at hflag
          exact not_goodChain_of_cbcFlag s.1 iv _ us hl hflag
        · rw [List.length_map]
          gcongr <;> exact hvm
  · cases q with
    | inl j =>
      change x∈((ProbComp.unifOracle j).map (·,s)).support at hx
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      simp
    | inr q =>
      change x∈(freshQ p n b q s).support at hx
      rcases hq : CPACipher.lorPair p b q.2 with _ | msg
      · rw [freshQ_none p n b q hq, PMF.mem_support_pure_iff] at hx
        subst hx; simp
      · rw [freshQ_some p n b q msg hq] at hx
        obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        have hl := length_of_mem_iv_blocksU hr
        have hvm : (toBlocks n msg).length ≤ ℓ := by
          rw [length_toBlocks]; exact hv msg (CTR.isMsg_of_lorPair hq)
        simp only [Sum.elim_inr,length_cbcCache _ _ _ _ hl]
        omega


end Foundations.NonceCBCBirthday
