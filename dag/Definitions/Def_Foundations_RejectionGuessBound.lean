import Definitions.Def_Foundations_RejectionGuess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-! The adaptive union bound in Theorem 9.1, in the number of decryption
queries. Each summand is a stopped single-candidate CI oracle computation,
whose encryption oracle is the existing AE.ciOracle. -/
namespace Foundations.RejectionGuess
open SigabaNeo Cslib AuthenticatedRejection RejectionRouter
open scoped ENNReal

def charge (q : ℕ ⊕ Q) : ℕ :=
  q.elim (fun _ => 0) (fun op => if op.1 = 0 then 0 else 1)

noncomputable def flagP {α : Type} (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : W)
    (P : Program α) (cs : History) (f : Bool) : ℝ≥0∞ :=
  (ProbOracleComp.runWith (oracle p impl one b true k) P (cs,f)).toOuterMeasure CSKit.flagged

theorem avg_bind {α β : Type} (μ : PMF α) (K : α → PMF β) (f : β → ℝ≥0∞) :
    avg (μ.bind K) f = avg μ (fun a => avg (K a) f) := by
  simp only [avg,PMF.bind_apply,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => mul_assoc .. 

theorem branch_le (μ : PMF Bool) (f : Bool → ℝ≥0∞) (h : f true ≤ 1) :
    avg μ f ≤ μ true + f false := by
  have ha := mul_le_mul' (μ.coe_le_one false) (le_refl (f false))
  have hb := mul_le_mul' (le_refl (μ true)) h
  simpa [avg,tsum_fintype,Fintype.sum_bool,add_comm] using add_le_add hb ha

theorem query_flag {α : Type} (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : W)
    (q : Q) (K : W → Program α) (cs : History) :
    flagP p impl one b k (.liftBind (.inr q) K) cs false =
      avg (localOracle p impl one b k q cs) (fun r => avg (hazard p impl k q cs)
        (fun z => flagP p impl one b k (K r.1) r.2 z)) := by
  unfold flagP
  rw [Split.runWith_liftBind_inr,PMF.toOuterMeasure_bind_apply]
  change avg (oracle p impl one b true k q (cs,false)) _ = _
  rw [factor_step,avg_bind]
  apply congrArg _
  funext r
  rw [avg_map]
  rfl

theorem flag_le_sum {α : Type} (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : W)
    {P : Program α} {n : ℕ} (hb : OracleComp.IsCostBounded charge P n) (cs : History) :
    flagP p impl one b k P cs false ≤ ∑ j ∈ Finset.range n, score p impl one b k P cs j := by
  induction hb generalizing cs with
  | pure a n =>
    have h : flagP p impl one b k (pure a) cs false = 0 := by
      simp [flagP,ProbOracleComp.runWith_pure,PMF.toOuterMeasure_pure_apply,CSKit.flagged]
    rw [h]
    exact zero_le'
  | liftBind a cont n hcont ih =>
    rcases a with m | q
    · change flagP p impl one b k (.liftBind (.inl m) cont) cs false ≤
        ∑ j ∈ Finset.range (n+0), score p impl one b k (.liftBind (.inl m) cont) cs j
      simp only [Nat.add_zero,score.eq_2,← avg_sum]
      change (ProbOracleComp.runWith _ (.liftBind (.inl m) cont) _).toOuterMeasure _ ≤ _
      rw [Split.runWith_liftBind_inl,PMF.toOuterMeasure_bind_apply]
      exact avg_mono _ (fun i => ih i cs)
    · change flagP p impl one b k (.liftBind (.inr q) cont) cs false ≤
        ∑ j ∈ Finset.range (n + (if q.1 = 0 then 0 else 1)),
          score p impl one b k (.liftBind (.inr q) cont) cs j
      rw [query_flag]
      by_cases he : q.1 = 0
      · have hs (j : ℕ) : score p impl one b k (.liftBind (.inr q) cont) cs j =
            avg (localOracle p impl one b k q cs) (fun r => score p impl one b k (cont r.1) r.2 j) := by
          cases j <;> simp only [score.eq_3,score.eq_4,he,ite_true]
        simp only [he,ite_true,Nat.add_zero,hazard,avg_pure,hs,← avg_sum]
        exact avg_mono _ (fun r => ih r.1 r.2)
      · simp only [localOracle,hazard,he,ite_false,avg_pure]
        rw [Finset.sum_range_succ',score.eq_3,if_neg he]
        simp only [score.eq_4,he,ite_false]
        have hh : flagP p impl one b k (cont (rejectWord cs q.2)) cs true ≤ 1 := ElGamal.outer_le_one _ _
        exact (branch_le _ _ hh).trans (by rw [add_comm]; exact add_le_add (ih _ cs) le_rfl)

noncomputable def ciProbability (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool)
    (A : Machine 2) (j : ℕ) : ℝ :=
  (avg (uniformWord p.keyLen) (fun k => trial p impl one b k
    (A.machine.runOracle A.time (Cipher.paramsWord p)) [] j)).toReal

theorem sum_bound (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2)
    (n : ℕ) (hb : OracleComp.IsCostBounded charge
      (A.machine.runOracle A.time (Cipher.paramsWord p)) n) :
    prob (game p impl one b true A) (fun r => r.2.2 = true) ≤
      ∑ j ∈ Finset.range n, ciProbability p impl one b A j := by
  let P := A.machine.runOracle A.time (Cipher.paramsWord p)
  let K := uniformWord p.keyLen
  have h : avg K (fun k => flagP p impl one b k P [] false) ≤
      ∑ j ∈ Finset.range n, avg K (fun k => trial p impl one b k P [] j) := by
    rw [← avg_sum]
    exact avg_mono _ (fun k => by simpa only [trial_eq] using flag_le_sum p impl one b k hb [])
  have fin (j : ℕ) : avg K (fun k => trial p impl one b k P [] j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← avg_const K 1]; exact avg_mono _ (fun _ => PMF.coe_le_one _ true))
  have hh := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => fin j)) h
  rw [ENNReal.toReal_sum (fun j _ => fin j)] at hh
  simpa only [prob,game,PMF.toOuterMeasure_bind_apply,ciProbability,P,K,avg,flagP,Machine.runWith,CSKit.flagged] using hh

end Foundations.RejectionGuess
