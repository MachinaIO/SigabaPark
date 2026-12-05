import Definitions.Def_Foundations_ThresholdDealerSharing
import Definitions.Def_Foundations_ThresholdReductionSetupTape

/-! Aggregation after the DKG bulletin board has selected and verified its
dealers. An arbitrary selected transcript with committed exponents and a
valid encrypted-share relation contributes evaluations of one polynomial at
all recipients. The recipient tape sums every individually decrypted word.
One independent bounded-coin dealer hides the other coefficient sum. -/
namespace Foundations.ThresholdDKGAggregate
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Probability Cslib.Probability.PMF
open ThresholdFeldmanSharing ThresholdElGamalFull ThresholdDealerSharing PrimeShamirTapeSchemes
open scoped ENNReal
variable {q k n m : ℕ} [Fact q.Prime] {G PK SK Coins Ct : Type} [CommGroup G]

theorem aggregate {w : ℕ} (hw : 2*q≤2^w) (g : G) (hg : g^q=1) (inj : Function.Injective (power (q := q) g))
    (pk : Fin n → PK) (sk : Fin n → SK) (x : Fin n → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (dec : SK → Ct → ZMod q)
    (correct : ∀ i a r,dec (sk i) (enc (pk i) a r)=a) (ts : Fin m → Proposal n k G Ct)
    (accepted : ∀ j,relation g pk x enc (ts j))
    (inGroup : ∀ j l,∃ a : ZMod q,(ts j).commitment l=power g a) :
    ∃ c : Fin m → Fin k → ZMod q, (∀ j,(ts j).commitment=commit g (c j)) ∧
      (∀ i,(recovery w (fun _ : Fin m => (1:ZMod q))).run
        (pack w (fun j => dec (sk i) ((ts j).ciphertext i))) =
        PMF.pure (toBits w (share (∑ j,c j) (x i)).val)) ∧
      (recovery w (fun _ : Fin m => (1:ZMod q))).cost ≤
        1000000000000000000*(w*m+PrimeShamirTape.work w (w*m) 1 0+10)^3 := by
  choose c hc using inGroup
  have hc' (j) : (ts j).commitment=commit g (c j) := funext (hc j)
  refine ⟨c,hc',?_,recovery_cost ..⟩
  intro i
  have hh (j) : dec (sk i) ((ts j).ciphertext i)=share (c j) (x i) := by
    have hv := accepted_decrypt g pk x enc dec (sk i) i (correct i) (ts j) (accepted j)
    rw [hc' j] at hv
    exact (accepts_iff g hg inj _ _ _).mp hv
  rw [recover hw]
  simp only [one_mul,hh,sum_dealers]

theorem bounded_dealer (b : ℕ) (μ : PMF (Fin k → ZMod q)) {α : Type}
    (finish : (Fin k → ZMod q) → PMF α) :
    CloseTo (μ.bind (fun c => (LinearSigma.draws q b k).bind (fun r => finish (r+c))))
      ((uniformOfFintype (Fin k → ZMod q)).bind finish) ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  have h := CloseTo.bind_right μ (fun c _ => (ThresholdReductionSetupTape.draws_close (q := q) b k).bind_left (fun r => finish (r+c)))
  have eq := congrArg (fun ν : PMF (Fin k → ZMod q) => ν.bind finish) (uniform_aggregate μ)
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def] at eq
  exact eq ▸ h

end Foundations.ThresholdDKGAggregate
