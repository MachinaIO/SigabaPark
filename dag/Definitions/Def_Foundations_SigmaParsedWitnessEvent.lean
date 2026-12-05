import Definitions.Def_Foundations_SigmaReplayWitness
import Definitions.Def_Foundations_SigmaBookRetryMass

/-! Boneh–Shoup, Theorem 19.24. Condition on the selected verifier query.
The fresh challenge and every subsequent transition are sampled. Count an
extraction only if its output encodes an actual witness for the saved statement. -/
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
namespace Foundations.SigmaParsedWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed
open SigmaBookRetryMass (Chal Continue)
open SigmaBookSnapshot (Q Log)
abbrev Word := List Bool
def slot (B j w : ℕ) (raw : Word) := (raw.drop (B+j*w)).take w
def selected (j : ℕ) (raw : Word) := raw[j]?.getD false
structure Context (R : Relation) where
  y : R.Y
  t : Word
  z : Word
  B : ℕ
  j : Fin B
open Classical in
noncomputable def eligible {R : Relation} (p : Params) (V : Interface) (u : Context R) (e ans : Word) :=
  selected u.j.val ans && decide ((slot u.B u.j.val V.response ans).length=V.response ∧
    Accepting p V.impl u.y u.t e (slot u.B u.j.val V.response ans))
noncomputable def extractRun {R : Relation} (p : Params) (V : Interface) (u : Context R) (old e ans : Word) :=
  if old≠e ∧ eligible p V u e ans then
    (extract (R:=R) p V.impl u.y u.t old u.z e (slot u.B u.j.val V.response ans)).map fun w => true::encodeTuple [w]
  else PMF.pure []
open Classical in
noncomputable def valid {R : Relation} (y : R.Y) (raw : Word) :=
  decide (∃ w,R.IsWitWord w y ∧ raw=true::encodeTuple [w])
private theorem always (D : PMF Word) (f : Word → Bool) (h : ∀ z∈D.support,f z=true) : D.map f=PMF.pure true := by
  exact (Probability.PMF.map_congr_on_support D f (fun _ => true) h).trans (PMF.map_const ..)
theorem one {R : Relation} (p : Params) (V : Interface) (br : Branch R p V) (sound : SpecialSound R p V.impl)
    (u : Context R) (old e ans : Word) (ht : u.t.length=V.commit) (ho : IsChal p old) (he : IsChal p e)
    (hz : u.z.length=V.response) (ok : Accepting p V.impl u.y u.t old u.z) :
    ((extractRun p V u old e ans).map (valid (R:=R) u.y))=PMF.pure (decide (old≠e) && eligible p V u e ans) := by
  classical
  unfold extractRun
  split
  next hit =>
    have hh := hit.2
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at hh
    have raw := sound u.y u.t old u.z e (slot u.B u.j.val V.response ans) ho he hit.1 ok hh.2.2
    rw [show (decide (old≠e) && eligible p V u e ans)=true by simp [hit.1,hit.2],PMF.map_comp]
    apply always
    intro z hzmem
    exact decide_eq_true ⟨z,raw z hzmem,rfl⟩
  next miss =>
    have g : (decide (old≠e) && eligible p V u e ans)=false := by simpa [Bool.and_eq_true] using miss
    rw [g,PMF.pure_map];simp [valid]
end Foundations.SigmaParsedWitness
