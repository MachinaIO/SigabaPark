import Definitions.Def_Foundations_RejectionCIDriver

/-! Theorem 9.1, p. 363. Every selected ciphertext fits in the source
machine's clock. Consequently extracting the actual word loses no successful
trial. A run that never selects a candidate outputs the empty word. -/
namespace Foundations.RejectionCIScore
open SigabaNeo Cslib RejectionGuess RejectionFrozen AuthenticatedRejection
open scoped ENNReal

theorem bounded {α σ : Type} (T : ℕ) (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (P : Program α)
    (hq : ProbOracleComp.QueriesSatisfy (fun q : Q => q.2.length ≤ T) P) (cs : History)
    (j : ℕ) (u : σ) (r : Option W × σ)
    (hr : r ∈ (ProbOracleComp.runWith O (picker p one b P cs j) u).support) :
    (r.1.getD []).length ≤ T := by
  induction P using PFunctor.FreeM.induction generalizing cs j u with
  | pure a =>
    change r ∈ (PMF.pure (none,u)).support at hr
    rw [PMF.mem_support_pure_iff] at hr; subst r; simp
  | lift_bind a cont ih =>
    obtain ⟨hsize,hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
    rcases a with n | q
    · rw [← PFunctor.FreeM.liftBind_eq,picker.eq_2] at hr
      have he : ProbOracleComp.runWith O (OracleComp.query (.inl n) >>= fun i => picker p one b (cont i) cs j) u =
          (ProbComp.unifOracle n).bind fun i => ProbOracleComp.runWith O (picker p one b (cont i) cs j) u :=
        Split.runWith_liftBind_inl _ _ _ _
      rw [he] at hr
      rw [PMF.mem_support_bind_iff] at hr
      obtain ⟨i,_,hi⟩ := hr
      exact ih i (hcont i) _ _ _ hi
    · rw [← PFunctor.FreeM.liftBind_eq] at hr
      cases j <;> first | rw [picker.eq_3] at hr | rw [picker.eq_4] at hr
      all_goals split at hr
      all_goals try (split at hr)
      all_goals try (split at hr)
      all_goals first
        | exact ih _ (hcont _) _ _ _ hr
        | rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.mem_support_bind_iff] at hr
          obtain ⟨z,_,hz⟩ := hr
          exact ih _ (hcont _) _ _ _ hz
        | rw [ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff] at hr
          subst r
          exact hsize

theorem exact_output {σ : Type} (A : Machine 2) (L : ℕ) (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (hL : 1 ≤ L)
    (hc : ∀ q u r, r ∈ (O q u).support → r.1.length ≤ L)
    (x : W) (cs : History) (j : ℕ) (u : σ) :
    ((RejectionCIDriver.machine A L).runWith (RejectionCIDriver.host A.time p one b O) x ((cs,.inl j),u)).map
      (fun r => (r.1,r.2.2)) =
      (ProbOracleComp.runWith O (picker p one b (A.machine.runOracle A.time x) cs j) u).map
        (fun r => (r.1.getD [],r.2)) := by
  rw [RejectionCIDriver.run A L p one b O hL hc]
  apply Cslib.Probability.PMF.map_congr_on_support
  intro r hr
  rw [List.take_of_length_le (bounded A.time p one b O _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).2 cs j u r hr)]

theorem host_length (p : Cipher.Params) (impl : Impl AE.sig) (k : W) (q : Fin 1 × W)
    (u : History) (r : W × History) (hr : r ∈ (AE.ciOracle p impl k q u).support) :
    r.1.length ≤ (impl.machine AE.Alg.enc).time+1 := by
  unfold AE.ciOracle at hr
  split at hr
  · rw [PMF.mem_support_map_iff] at hr
    obtain ⟨c,hc,rfl⟩ := hr
    exact (ElGamalR.length_out1_le impl AE.Alg.enc _ _ c hc).trans (Nat.le_succ _)
  · rw [PMF.mem_support_pure_iff] at hr; subst r; simp

/-- A word-output machine with the driver's law wins at least the stopped
trial's probability in the original CI experiment. -/
theorem success (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2)
    (j : ℕ) (B : Machine 1)
    (hB : ∀ k, B.runWith (AE.ciOracle p impl k) (Cipher.paramsWord p) [] =
      ((RejectionCIDriver.machine A ((impl.machine AE.Alg.enc).time+1)).runWith
        (RejectionCIDriver.host A.time p one b (AE.ciOracle p impl k))
        (Cipher.paramsWord p) (([],.inl j),[])).map (fun r => (r.1,r.2.2))) :
    ciProbability p impl one b A j ≤ prob (AE.ciExp p impl B) (fun w => w = true) := by
  let x := Cipher.paramsWord p
  let P := A.machine.runOracle A.time x
  have hk (k : W) : trial p impl one b k P [] j ≤
      ((B.runWith (AE.ciOracle p impl k) x []).bind
        (fun r => attempt p impl k r.1 r.2)) true := by
    rw [show x = Cipher.paramsWord p from rfl,hB,exact_output _ _ _ _ _ _ (by omega) (host_length p impl k),
      PMF.bind_map]
    unfold trial
    simp only [PMF.bind_apply]
    apply ENNReal.tsum_le_tsum
    rintro ⟨a,cs⟩
    apply mul_le_mul' le_rfl
    cases a <;> simp [check,Function.comp_def]
  rw [prob,show {a : Bool | a = true} = {true} from rfl, PMF.toOuterMeasure_apply_singleton]
  apply ENNReal.toReal_mono (by exact ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one _ _) ENNReal.one_lt_top))
  change avg _ _ ≤ (AE.ciExp p impl B) true
  simpa [avg,AE.ciExp,PMF.bind_apply,attempt,x,P] using avg_mono (uniformWord p.keyLen) hk

end Foundations.RejectionCIScore
