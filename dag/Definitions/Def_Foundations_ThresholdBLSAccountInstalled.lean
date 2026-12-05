import Definitions.Def_Foundations_ThresholdBLSAccountGame
import Definitions.Def_Foundations_ThresholdBLSAccountSetup

/-! With a designated victim the compiled installer supplies the exact public roster and the leaked keys to the accountable machine. -/
namespace Foundations.ThresholdBLSAccountInstalled
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)
variable {n : ℕ} (v : Fin (n+1)) (state : W)

def keys (k : F P) (r : Fin n → F P) := v.insertNth (α:=fun _ => F P) k r

theorem leak (k : F P) (r : Fin n → F P) :
    ThresholdBLSFraming.leak P v (keys P v k r)=keys P v 0 r := by
  funext i
  induction i using Fin.succAboveCases v <;> simp [keys,ThresholdBLSFraming.leak]

def view (a : Fin (n+1) → F P) := encodeTuple [state,encodeTuple (List.ofFn fun i => P.val.g2 (a i).val),
  encodeTuple (List.ofFn fun i => bits P (ThresholdBLSFraming.leak P v a i))]

noncomputable def machine (A : Machine 2) (t : ℕ) :=
  ThresholdBLSAccountGame.machine P (ThresholdBLSAccountSetup.machine P v state t) A (n+1)

open Classical in
noncomputable def play (A : Machine 2) (threshold Q : ℕ) (a : Fin (n+1) → F P) (H : M → F P) :=
  (A.runWith (BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H)) (view P v state a) []).map fun z =>
    decide (ThresholdBLSFraming.won P v threshold a H (ThresholdBLSAccountSource.output code (n+1) z.1,z.2))

theorem installed (A : Machine 2) (threshold Q t : ℕ) (k : F P) (H : M → F P) :
    prob ((ThresholdBLSCoins.vector P t).bind fun r => play P code v state A threshold Q (keys P v k r) H) (·=true) ≤
    prob (((machine P v state A t).runWith (BLSForgery.handler P code Q (scalar P k) (scalar P ∘ H)) (P.val.g2 k.val) []).map
      (fun z => BLSForgery.finish P code (scalar P k) (scalar P ∘ H) z.1 z.2)) (BLSMarking.eligible Q) := by
  classical
  have target (r : Fin n → F P) : keys P v k r v=k := by simp [keys]
  have same (r : Fin n → F P) : ThresholdBLSAccountSetup.record P state v k r =
      ThresholdBLSAccountWin.record P (keys P v k r) v (view P v state (keys P v k r)) := by
    simp only [view,ThresholdBLSAccountWin.record,leak]
    rfl
  have setup := ThresholdBLSAccountSetup.run P v state t k
  rw [funext same] at setup
  have h := ThresholdBLSAccountGame.bound P code _ A _ (fun _ => v) (fun _ => threshold) (keys P v k)
    (fun r => view P v state (keys P v k r)) k H Q target setup
  simpa only [play,target,machine] using h

end Foundations.ThresholdBLSAccountInstalled
