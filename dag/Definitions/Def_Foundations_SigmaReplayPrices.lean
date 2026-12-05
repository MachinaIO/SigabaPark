import Definitions.Def_Foundations_SigmaReplayPaid

/-! # Charging individual sessions in the bounded replay machine
Boneh–Shoup, Theorem 19.24. A selected rare session can be charged the entire
clock. Other sessions pay for a geometric retry at their own success rate.
The jobs may be arbitrarily correlated before replay starts. -/
namespace Foundations.SigmaReplayPrices
open SigabaNeo Cslib SigmaShares SigmaReplayQueue SigmaReplayLoop SigmaReplayCutoff SigmaReplayPaid
open scoped ENNReal

/-- Only the occupied prefix of either tape matters for the list of pending sessions. -/
def Holds (j : ℕ) (flags jobs : Wd) : List Wd → Prop
  | [] => flags.headD false=false
  | w::ws => flags.headD false=true ∧ jobs.take j=w ∧ Holds j (flags.drop 1) (jobs.drop j) ws

theorem pad (j : ℕ) (f x : Wd) (ws : List Wd) (h : Holds j f x ws)
    (len : j*ws.length ≤ x.length) (fl : ws.length ≤ f.length) :
    Holds j (f++[false]) (x++List.replicate j false) ws := by
  induction ws generalizing f x with
  | nil => cases f <;> simpa [Holds] using h
  | cons w ws ih =>
    obtain ⟨hf,hx,tail⟩ := h
    have jl : j≤x.length := by simp only [List.length_cons,Nat.mul_succ] at len;omega
    have pos : 1≤f.length := by simp at fl;omega
    refine ⟨?_,?_,?_⟩
    · cases f <;> simpa using hf
    · simpa [List.take_append_of_le_length jl] using hx
    · rw [List.drop_append_of_le_length pos,List.drop_append_of_le_length jl]
      apply ih _ _ tail <;> simp_all [Nat.mul_succ] <;> omega

def credit (c : Wd → ℝ≥0∞) (ws : List Wd) := (ws.map c).sum

theorem terminal (K j a : ℕ) (trial : Wd → PMF (Bool × Wd)) (c : Wd → ℝ≥0∞)
    (pay : ∀ w,(K:ℝ≥0∞)≤c w ∨ 1≤(trial w).map Prod.fst true*c w)
    (k : ℕ) (hk : k≤K) (s : State) (ws : List Wd)
    (hold : Holds j s.flags s.jobs ws) (len : j*ws.length≤s.jobs.length) (fl : ws.length≤s.flags.length) :
    k*mean (iterate (step j a trial) k s) busy ≤ credit c ws := by
  have atMost (m : ℕ) (s : State) : mean (iterate (step j a trial) m s) busy ≤ 1 := by
    rw [←mean_const (iterate (step j a trial) m s) 1]
    exact mean_mono _ _ _ fun t _ => by unfold busy;split <;> simp
  induction k generalizing s ws with
  | zero => simp
  | succ k ih =>
    cases ws with
    | nil =>
      change s.flags.headD false=false at hold
      have inert : step j a trial s=PMF.pure s := by simp only [step,next,hold,Bool.false_and,Bool.false_eq_true,ite_false];exact PMF.map_const ..
      have all (m : ℕ) : iterate (step j a trial) m s=PMF.pure s := by induction m <;> simp [iterate, inert, *]
      simp only [all,mean_pure,busy,hold,Bool.false_eq_true,ite_false,mul_zero,zero_le]
    | cons w ws =>
      obtain ⟨hf,hx,tail⟩ := hold
      have cc : credit c (w::ws)=c w+credit c ws := by simp [credit]
      rw [cc]
      rcases pay w with high | paid
      · calc _ ≤ ((k+1:ℕ):ℝ≥0∞)*1 := mul_le_mul_right (atMost (k+1) s) _
             _ ≤ c w+credit c ws := by rw [mul_one];exact ((Nat.cast_le.mpr hk).trans high).trans le_self_add
      let μ := trial w
      let cost := fun b : Bool => if b then credit c ws else c w+credit c ws
      let nextS := fun p : Bool × Wd => next j a s p.1 p.2
      have charge (p : Bool × Wd) : k*mean (iterate (step j a trial) k (nextS p)) busy ≤ cost p.1 := by
        cases hit : p.1 with
        | false =>
          simpa [nextS,next,hf,hit,cost,cc] using ih (by omega) s (w::ws) ⟨hf,hx,tail⟩ len fl
        | true =>
          simp only [nextS,next,hf,hit,Bool.true_and,ite_true,cost]
          apply ih (by omega)
          · apply pad _ _ _ _ tail <;> simp_all [Nat.mul_succ] <;> omega
          · simp_all [advance,Nat.mul_succ];omega
          · simp_all [advance];omega
      have decomp (p : Bool × Wd) : cost p.1=credit c ws + c w * bit (decide (p.1=false)) := by cases h : p.1 <;> simp [cost,bit,add_comm]
      have expected : mean μ (fun p => cost p.1)=credit c ws + c w * (μ.map Prod.fst false) := by
        simp_rw [decomp];rw [mean_add,mean_const,mean_scale,bit_mass]
      have bound := mean_mono μ _ _ (fun p _ => charge p)
      rw [mean_scale,expected] at bound
      have total : μ.map Prod.fst true*c w + μ.map Prod.fst false*c w=c w := by rw [←add_mul,complement,one_mul]
      have e : mean (iterate (step j a trial) (k+1) s) busy =
          mean μ (fun p => mean (iterate (step j a trial) k (nextS p)) busy) := by
        rw [iterate,mean_bind,step,hx,mean,Probability.PMF.tsum_map_mul];rfl
      rw [Nat.cast_succ,add_mul,one_mul]
      rw [← e] at bound
      apply (add_le_add bound (atMost (k+1) s)).trans
      calc _ ≤ (credit c ws+c w*μ.map Prod.fst false)+μ.map Prod.fst true*c w := add_le_add le_rfl paid
           _ = (μ.map Prod.fst true*c w+μ.map Prod.fst false*c w)+credit c ws := by ac_rfl
           _ = _ := by rw [total]
end Foundations.SigmaReplayPrices
