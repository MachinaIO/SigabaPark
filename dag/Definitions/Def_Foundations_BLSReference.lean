import Definitions.Def_Foundations_BLSExtraction
import Definitions.Def_Foundations_Pairing_Target

/-!
# Reference co-CDH solver for the BLS proof

The challenger instance is split at the specified G1 and G2 widths.
The reference solver samples private marks and scalars and runs the
forger with the simulated replies. Its last calculation is a costed
scalar machine. Sampling and memoizing the private table are still
reference-level operations in this solver.
-/
namespace Foundations.BLSReference
open SigabaNeo Cslib Pairing BLSGroupROM BLSArithmetic BLSExtraction BLSSimulation ROM

variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : Certified.Params) (code : I ↪ Word)

noncomputable def finish (u : BasePoint) (mask : I → Scalar P) (w : Word) : PMF Word :=
  match decodeArgs 2 w with
  | some [m,sig] =>
    match decodeBy code m with
    | some j => (CurveScalar.machine P.val.curve P.val.q.log2).M.run (extractInput P u (mask j) sig)
    | none => PMF.pure []
  | _ => PMF.pure []

noncomputable def solver (Q : ℕ) (A : Machine 2) (u v : BasePoint) (pk : Word) : PMF Word := do
  let marks ← Probability.PMF.pi (fun _ : I => BLSMarking.coin Q)
  let mask ← Probability.PMF.pi (fun _ : I => uniformScalar P)
  let (w,_) ← A.runWith (simulated P code Q u v marks mask) pk []
  finish P code u mask w

noncomputable def onInstance (Q : ℕ) (A : Machine 2) (w : Word) : PMF Word :=
  let n := 2*P.val.curve.width+1
  let k := 4*P.val.curve.width+1
  solver P code Q A (readPoint P (w.take n)) (readPoint P (w.drop (n+k))) ((w.drop n).take k)

def favorable (Q : ℕ) (marks : I → Bool) (t : BLSMarking.Transcript I) : Prop :=
  match t with
  | none => False
  | some (j,S) => BLSMarking.eligible Q t ∧ ∀ i, marks i ∈ BLSMarking.allowable S j i

open Classical in
noncomputable def wins (Q : ℕ) (a : Scalar P) (H : I → Scalar P) (marks : I → Bool)
    (o : Word × List I) : Bool :=
  decide (favorable Q marks (BLSForgery.finish P code a H o.1 o.2))

theorem successful (Q : ℕ) (a b : Scalar P) (marks : I → Bool) (mask : I → Scalar P)
    (w : Word) (s : List I) (h : wins P code Q a (shifted P b marks mask) marks (w,s) = true) :
    ¬ contaminated marks s ∧ finish P code (point P a.val) mask w =
      PMF.pure (P.val.g1 (a.val*b.val%P.val.q)) := by
  classical
  simp only [wins,decide_eq_true_eq] at h
  unfold BLSForgery.finish at h
  split at h
  next m sig hm =>
    simp only [finish,hm]
    split at h
    next j hj =>
      rw [hj]
      split at h
      next hv =>
        obtain ⟨eligible,good⟩ := h
        obtain ⟨fresh,_⟩ := eligible
        have markj : marks j = true := by simpa [BLSMarking.allowable] using good j
        have e : shifted P b marks mask j = mask j + b := by simp [shifted,exponent,markj]
        rw [e] at hv
        refine ⟨?_,marked_extract P (Target.faithful P) a b (mask j) sig hv⟩
        rintro ⟨i,hi,hmk⟩
        have his : i ∈ s.toFinset := List.mem_toFinset.mpr hi
        have hn : i ≠ j := fun hij => fresh (hij ▸ his)
        simpa [BLSMarking.allowable,hn,his,hmk] using good i
      next => exact False.elim h
    next => exact False.elim h
  next => exact False.elim h

theorem fixed_tables (Q : ℕ) (A : Machine 2) (a b : Scalar P) (marks : I → Bool)
    (mask : I → Scalar P) :
    let H := shifted P b marks mask
    ((A.runWith (BLSForgery.handler P code Q a H) (P.val.g2 a.val) []).map
      (wins P code Q a H marks)) true ≤
    ((A.runWith (simulated P code Q (point P a.val) (point P b.val) marks mask)
      (P.val.g2 a.val) []).bind fun o => finish P code (point P a.val) mask o.1)
      (P.val.g1 (a.val*b.val%P.val.q)) := by
  classical
  dsimp only
  rw [PMF.map_apply,PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  rintro ⟨w,s⟩
  by_cases hw : wins P code Q a (shifted P b marks mask) marks (w,s) = true
  · obtain ⟨clean,hit⟩ := successful P code Q a b marks mask w s hw
    rw [simulate_clean P code Q a b marks mask A w s clean,hit]
    simp [hw,PMF.pure_apply]
  · simp [hw]

end Foundations.BLSReference
