import Definitions.Def_Foundations_SigmaReplayCutoff

/-! # An explicit runtime bound for the global multi-extraction queue
If every live job succeeds with conditional probability at least 1/L,
the potential L times the number of pending positions pays every replay.
The timeout bound counts jobs actually present in the input, including
arbitrary nonblank initial result buffers. -/
namespace Foundations.SigmaReplayPaid
open SigabaNeo Cslib SigmaReplayQueue SigmaReplayLoop SigmaReplayCutoff SigmaShares
open scoped ENNReal
noncomputable def charge (L : ℕ) (s : State) : ℝ≥0∞ := L*(s.flags.count true : ℕ)
def bit (b : Bool) : ℝ≥0∞ := if b then 1 else 0

theorem bit_mass (μ : PMF (Bool × Wd)) (b : Bool) :
    mean μ (fun p => bit (decide (p.1=b)))=(μ.map Prod.fst) b := by
  classical
  rw [PMF.map_apply]
  apply tsum_congr;intro p
  by_cases eq : p.1=b
  · simp [bit,eq]
  · simp [bit,eq,Ne.symm eq]
theorem complement (μ : PMF (Bool × Wd)) :
    (μ.map Prod.fst) true + (μ.map Prod.fst) false=1 := by
  have e := (μ.map Prod.fst).tsum_coe
  simpa [tsum_fintype,add_comm] using e

theorem one (L : ℕ) (j a : ℕ) (trial : Wd → PMF (Bool × Wd)) (s : State)
    (pay : s.flags.headD false=true → 1≤(trial (s.jobs.take j)).map Prod.fst true*L) :
    busy s+mean (step j a trial s) (charge L) ≤ charge L s := by
  let μ := trial (s.jobs.take j)
  rw [step,mean,Probability.PMF.tsum_map_mul]
  cases mode : s.flags.headD false with
  | false =>
    simp only [next,mode,Bool.false_and,ite_false,busy,zero_add,Bool.false_eq_true]
    exact (mean_const μ (charge L s)).le
  | true =>
    let n := s.flags.tail.count true
    have count : s.flags.count true=n+1 := by
      cases eq : s.flags with
      | nil => simp [eq] at mode
      | cons b bs => cases b <;> simp_all [n]
    have advance_count (z : Wd) : (advance j a s z).flags.count true=n := by simp [advance,n]
    have val (p : Bool × Wd) :
        charge L (next j a s p.1 p.2)=(L:ℝ≥0∞)*n+L*bit (decide (p.1=false)) := by
      unfold next
      rw [mode]
      cases b : p.1 <;> simp [charge,advance_count,count,bit,mul_add]
    have m : mean μ (fun p => charge L (next j a s p.1 p.2))=(L:ℝ≥0∞)*n+L*(μ.map Prod.fst false) := by
      simp_rw [val]
      rw [mean_add,mean_const,mean_scale,bit_mass]
    change busy s + mean μ (fun p => charge L (next j a s p.1 p.2)) ≤ _
    rw [m,charge,count]
    have h := pay mode
    have eq : (μ.map Prod.fst true)*L+(μ.map Prod.fst false)*L=(L:ℝ≥0∞) := by
      rw [←add_mul,complement,one_mul]
    simp only [busy,mode,ite_true,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    calc 1+(L*n+L*(μ.map Prod.fst false)) ≤ (μ.map Prod.fst true)*L+(L*n+L*(μ.map Prod.fst false)) :=
            add_le_add h le_rfl
         _ = (L:ℝ≥0∞)*n+L := by
           calc _ = (L:ℝ≥0∞)*n+((μ.map Prod.fst true)*L+(μ.map Prod.fst false)*L) := by ac_rfl
                _ = _ := by rw [eq]

theorem timeout (B j a K L : ℕ) (R : Machine) (positive : 0<B) (trial : Wd → PMF (Bool × Wd))
    (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a) (s : State) (hs : Fits B j a s)
    (pay : ∀ t,Fits B j a t → t.flags.headD false=true → 1≤(trial (t.jobs.take j)).map Prod.fst true*L) :
    K*mean ((machine B j a K R).run (framed s)) (fun w => busy (decode (encodeTuple [w]))) ≤ L*(s.flags.count true : ℕ) :=
  machine_cutoff B j a K R positive trial run width s hs (charge L) (fun t ht => one L j a trial t (pay t ht))
end Foundations.SigmaReplayPaid
