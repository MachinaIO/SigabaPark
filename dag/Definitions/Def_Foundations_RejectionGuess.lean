import Definitions.Def_Foundations_RejectionRouter
import Definitions.Def_Foundations_Impl_SchnorrID_Split
import Definitions.Def_Foundations_Impl_EtM

/-! The fixed-index CI reduction for Boneh–Shoup Theorem 9.1 at the oracle
program level. Slots count only decryption requests. A selected request ends
the simulation before any later encryption could change ciphertext freshness. -/
namespace Foundations.RejectionGuess
open SigabaNeo Cslib AuthenticatedRejection RejectionRouter
open scoped ENNReal

abbrev W := List Bool
abbrev Q := Fin 2 × W
abbrev Program (α : Type) := Split.Prog Q W α
abbrev CIProgram (α : Type) := Split.Prog (Fin 1 × W) W α

/-- The CI challenger accepts the submitted ciphertext exactly when it is
fresh at submission and decrypts to an admissible message. -/
noncomputable def attempt (p : Cipher.Params) (impl : Impl AE.sig) (k w : W) (cs : History) :
    PMF Bool := if w ∈ cs then PMF.pure false
    else (AE.dec p impl k w).map fun d => decide (AE.AcceptsMsg p d)

noncomputable def hazard (p : Cipher.Params) (impl : Impl AE.sig) (k : W) (q : Q) (cs : History) :=
  if q.1 = 0 then PMF.pure false else attempt p impl k q.2 cs

theorem factor_step (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : W) (q : Q)
    (cs : History) (f : Bool) :
    oracle p impl one b true k q (cs,f) =
      (localOracle p impl one b k q cs).bind fun r =>
        (hazard p impl k q cs).map fun z => (r.1,r.2,f || z) := by
  unfold oracle localOracle hazard AE.ccaOracle
  by_cases he : q.1 = 0
  · simp only [he,ite_true,PMF.pure_map]
    split
    · simp [mark,validReply,he]
    · cases h : CPACipher.lorPair p b q.2 <;>
        simp [mark,validReply,he,PMF.map_comp,Function.comp_def,PMF.bind_map,PMF.bind_pure_comp] <;> rfl
  · simp only [he,ite_false,rejectWord,attempt]
    split
    · simp [mark,validReply]
    · simp only [PMF.pure_bind,PMF.map_comp,Function.comp_def]
      apply Cslib.Probability.PMF.map_congr_on_support
      intro d _
      by_cases hd : AE.AcceptsMsg p d <;> simp [AE.decAnswerIn,hd,mark,validReply,he]

/-- A stopped CI-host oracle program. A missing candidate is a failed trial.
For an encryption call the selected plaintext is the sole forwarded request.
The program returns immediately on the selected decryption call. -/
noncomputable def picker {α : Type} (p : Cipher.Params) (one b : Bool) :
    Program α → History → ℕ → CIProgram (Option W)
  | .pure _, _, _ => pure none
  | .liftBind (.inl n) cont, cs, j =>
      OracleComp.query (Sum.inl n) >>= fun i => picker p one b (cont i) cs j
  | .liftBind (.inr q) cont, cs, j =>
      if q.1 = 0 then
        if one && !cs.isEmpty then picker p one b (cont []) cs j else
          match CPACipher.lorPair p b q.2 with
          | none => picker p one b (cont []) cs j
          | some m => do
            let c ← ProbOracleComp.query (0,m)
            picker p one b (cont c) (c :: cs) j
      else match j with
        | 0 => pure (some q.2)
        | j+1 => picker p one b (cont (rejectWord cs q.2)) cs j

noncomputable def check (p : Cipher.Params) (impl : Impl AE.sig) (k : W) :
    Option W × History → PMF Bool
  | (none,_) => PMF.pure false
  | (some w,cs) => attempt p impl k w cs

noncomputable def trial {α : Type} (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool)
    (k : W) (P : Program α) (cs : History) (j : ℕ) :=
  ((ProbOracleComp.runWith (AE.ciOracle p impl k) (picker p one b P cs j) cs).bind
    (check p impl k)) true

/-- Expected value of a nonnegative score. -/
noncomputable def avg {α : Type} (μ : PMF α) (s : α → ℝ≥0∞) := ∑' x, μ x * s x

theorem avg_mono {α : Type} (μ : PMF α) {a b : α → ℝ≥0∞} (h : ∀ x, a x ≤ b x) :
    avg μ a ≤ avg μ b := ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)

theorem avg_const {α : Type} (μ : PMF α) (x : ℝ≥0∞) : avg μ (fun _ => x) = x := by
  rw [avg,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem avg_sum {α : Type} (μ : PMF α) (n : ℕ) (S : α → ℕ → ℝ≥0∞) :
    avg μ (fun x => ∑ j ∈ Finset.range n, S x j) = ∑ j ∈ Finset.range n, avg μ (fun x => S x j) := by
  simp only [avg,Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)

theorem avg_pure {α : Type} (x : α) (f : α → ℝ≥0∞) : avg (PMF.pure x) f = f x := by
  classical
  simp [avg,PMF.pure_apply]

theorem avg_map {α β : Type} (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    avg (μ.map g) f = avg μ (fun x => f (g x)) := by
  classical
  simp only [avg,PMF.map_apply,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1; funext x
  simp [ite_mul]

/-- Score of one indexed trial, recursively on the source computation. -/
noncomputable def score {α : Type} (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : W) :
    Program α → History → ℕ → ℝ≥0∞
  | .pure _, _, _ => 0
  | .liftBind (.inl n) cont, cs, j =>
      avg (ProbComp.unifOracle n) fun i => score p impl one b k (cont i) cs j
  | .liftBind (.inr q) cont, cs, j =>
      if q.1 = 0 then
        avg (localOracle p impl one b k q cs) fun r => score p impl one b k (cont r.1) r.2 j
      else match j with
        | 0 => attempt p impl k q.2 cs true
        | j+1 => score p impl one b k (cont (rejectWord cs q.2)) cs j

theorem trial_eq {α : Type} (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : W)
    (P : Program α) (cs : History) (j : ℕ) :
    trial p impl one b k P cs j = score p impl one b k P cs j := by
  induction P using PFunctor.FreeM.induction generalizing cs j with
  | pure a =>
    change ((ProbOracleComp.runWith _ (pure none : CIProgram _) cs).bind _) true = 0
    simp [ProbOracleComp.runWith_pure,check]
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · have e : ProbOracleComp.runWith (AE.ciOracle p impl k)
          (OracleComp.query (Sum.inl n) >>= fun i => picker p one b (cont i) cs j) cs =
          (ProbComp.unifOracle n).bind (fun i => ProbOracleComp.runWith (AE.ciOracle p impl k)
            (picker p one b (cont i) cs j) cs) := Split.runWith_liftBind_inl _ _ _ _
      rw [trial,picker.eq_2,score.eq_2,e,PMF.bind_bind,PMF.bind_apply]
      exact tsum_congr fun i => congrArg (_ * ·) (ih i cs j)
    · by_cases he : q.1 = 0
      · have pickEnc : picker p one b (.liftBind (.inr q) cont) cs j =
              (if one = true ∧ cs ≠ [] then picker p one b (cont []) cs j else
               match CPACipher.lorPair p b q.2 with
               | none => picker p one b (cont []) cs j
               | some m => ProbOracleComp.query (0,m) >>= fun c => picker p one b (cont c) (c::cs) j) := by
          cases j <;> first | rw [picker.eq_3,if_pos he] | rw [picker.eq_4,if_pos he]
          all_goals cases one <;> cases cs <;> simp
        have scEnc : score p impl one b k (.liftBind (.inr q) cont) cs j =
              avg (localOracle p impl one b k q cs) (fun r => score p impl one b k (cont r.1) r.2 j) := by
          cases j <;> simp [score,he]
        rw [trial,pickEnc,scEnc]
        simp only [localOracle,he,ite_true]
        split
        · rw [avg_pure]; exact ih [] cs j
        · cases h : CPACipher.lorPair p b q.2 with
          | none => rw [avg_pure]; exact ih [] cs j
          | some m =>
            have hm := EtM.isMsg_of_lorPair h
            rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
            simp only [AE.ciOracle,hm,ite_true,PMF.bind_map,PMF.bind_bind]
            rw [PMF.bind_apply,avg_map]
            exact tsum_congr fun c => congrArg (_ * ·) (ih c (c :: cs) j)
      · cases j with
        | zero =>
          rw [trial,picker.eq_3,score.eq_3,if_neg he,if_neg he,ProbOracleComp.runWith_pure,PMF.pure_bind]
          rfl
        | succ j =>
          rw [trial,picker.eq_4,score.eq_4,if_neg he,if_neg he]
          exact ih _ cs j

end Foundations.RejectionGuess
