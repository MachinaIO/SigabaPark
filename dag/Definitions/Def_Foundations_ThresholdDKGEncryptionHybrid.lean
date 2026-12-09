import Definitions.Def_Foundations_ThresholdDKGPublicSim
import CslibFrontier.Probability.Product

/-! The ciphertext hybrid in Theorem 22.12. Each coordinate is a
dealer/recipient encryption slot. Only honest-recipient slots are replaced.
For one transition, the distinguisher embeds the challenge ciphertext in
that slot, generates the other slots and runs the downstream simulated-proof
and board test. Public setup and test state may be correlated. -/
namespace Foundations.ThresholdDKGEncryptionHybrid
open Cslib.Probability.PMF
variable {N : ℕ} {S Msg Ct : Type} [Fintype Ct]
variable (setup : PMF S) (enc : S → Fin N → Msg → PMF Ct) (honest : Fin N → Bool)
variable (plain : S → Fin N → Msg) (zero : Msg) (test : S → (Fin N → Ct) → PMF Bool)

def slot (r : ℕ) (s : S) (i : Fin N) := enc s i (if i.val<r ∧ honest i then zero else plain s i)
noncomputable def game (r : ℕ) := setup.bind (fun s => (pi (slot enc honest plain zero r s)).bind (test s))

noncomputable def embed (i : Fin N) (replace : Bool) := setup.bind fun s =>
  (enc s i (if replace && honest i then zero else plain s i)).bind fun ct =>
    (pi (Function.update (slot enc honest plain zero i.val s) i (PMF.pure ct))).bind (test s)

theorem adjacent (i : Fin N) (b : Bool) :
    embed setup enc honest plain zero test i b =
      game setup enc honest plain zero test (if b then i.val+1 else i.val) := by
  unfold embed game
  apply congrArg (PMF.bind setup)
  funext s
  let r := if b then i.val+1 else i.val
  let dist := slot enc honest plain zero r s
  have same : enc s i (if b && honest i then zero else plain s i)=dist i := by
    cases b <;> simp [dist,r,slot]
  have other (v : Ct) : Function.update (slot enc honest plain zero i.val s) i (PMF.pure v)=
      Function.update dist i (PMF.pure v) := by
    funext j
    by_cases h : j=i
    · simp [h]
    · have hn : j.val≠i.val := fun hh => h (Fin.ext hh)
      have he : (j.val < r) ↔ (j.val < i.val) := by cases b <;> simp [r] <;> omega
      simp only [Function.update_of_ne h,dist,slot,he]
  simp only [same,other]
  rw [← PMF.bind_bind,pi_bind_update]

theorem loss (ε : ℝ) (h : ∀ i : Fin N,
    |((embed setup enc honest plain zero test i false) true).toReal -
      ((embed setup enc honest plain zero test i true) true).toReal| ≤ ε) :
    |((game setup enc honest plain zero test 0) true).toReal -
      ((game setup enc honest plain zero test N) true).toReal| ≤ N*ε := by
  let v := fun r => ((game setup enc honest plain zero test r) true).toReal
  have gap (i : Fin N) : |v i-v (i.val+1)|≤ε := by simpa [adjacent,v] using h i
  have iter (r : ℕ) (hr : r≤N) : |v 0-v r|≤r*ε := by
    induction r with
    | zero => simp
    | succ r ih =>
      exact (abs_sub_le _ (v r) _).trans ((add_le_add (ih (by omega)) (gap ⟨r,by omega⟩)).trans_eq (by push_cast;ring))
  exact iter N le_rfl

end Foundations.ThresholdDKGEncryptionHybrid
