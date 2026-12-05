import Definitions.Def_Foundations_ThresholdGapDH
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Expect

/-! Adaptive reduction of under-served tagged exponentiation to linear one-more
DH. The adversary receives both public power vectors. Each partial exponentiation
uses a single matrix query, and the final target and group element are chosen
after the full interaction. -/
namespace Foundations.ThresholdGapAdaptiveDH
open Cslib Cslib.Probability.PMF ThresholdGapSpan ThresholdGapDH ThresholdFeldmanSharing ThresholdElGamalFull
variable {q t : ℕ} [Fact q.Prime] {M G : Type} [Fintype M] [DecidableEq M] [CommGroup G]
abbrev Mat (q t : ℕ) (M : Type) := MatrixRow (ZMod q) M t
abbrev Q (q : ℕ) (M : Type) := M × ZMod q
abbrev AType (t : ℕ) (M G : Type) (q : ℕ) := (Fin t → G) → (M → G) →
  ProbOracleComp (fun _ : Q q M => G) (M × G)
def matrixOf (s : Q q M) : Mat q t M := row s.1 s.2
noncomputable def honest (g : G) (u : Fin t → ZMod q) (v : M → ZMod q)
    (s : Q q M) (l : List (Q q M)) :=
  PMF.pure (power (power g (v s.1)) (share u s.2),s::l)
noncomputable def matrixOracle (g : G) (u : Fin t → ZMod q) (v : M → ZMod q)
    (s : Mat q t M) (l : List (Mat q t M)) := PMF.pure (evaluate g u v s,s::l)
def serve (s : Q q M) := ProbOracleComp.query (spec:=fun _ : Mat q t M => G) (matrixOf s)
noncomputable def reduce (A : AType t M G q) (U : Fin t → G) (V : M → G) :=
  (fun a : M × G => (row (t:=t) a.1 (0:ZMod q),a.2)) <$> ProbOracleComp.simulate (serve (t:=t)) (A U V)

def seen (m : M) (l : List (Q q M)) := ((l.filter (fun z => z.1==m)).map Prod.snd).toFinset

def success (g : G) (u : Fin t → ZMod q) (v : M → ZMod q) (a : (M × G) × List (Q q M)) :=
  let L := seen a.1.1 a.2
  0∉L ∧ L.card<t ∧ a.1.2=power (power g (v a.1.1)) (share u 0)

theorem fixed (g : G) (hg : g^q=1) (u : Fin t → ZMod q) (v : M → ZMod q) (A : AType t M G q) :
    (ProbOracleComp.runWith (honest g u v) (A (power g ∘ u) (power g ∘ v)) []).toOuterMeasure
      {a | success g u v a} ≤
    (ProbOracleComp.runWith (matrixOracle g u v) (reduce A (power g ∘ u) (power g ∘ v)) []).toOuterMeasure
      {a | wins g u v a.2 a.1.1 a.1.2} := by
  let O := matrixOracle g u v
  let B := A (power g ∘ u) (power g ∘ v)
  let rep := List.map (matrixOf (t:=t) (q:=q) (M:=M))
  let O' := fun z => ProbOracleComp.runWith O (serve z)
  have step (z : Q q M) (l : List (Q q M)) :
      ((honest g u v) z l).map (fun (a,k) => (a,rep k))=O' z (rep l) := by
    change _ = ProbOracleComp.runWith O (ProbOracleComp.query (matrixOf z)) (rep l)
    rw [ProbOracleComp.runWith_query]
    simp [rep,honest,O,matrixOracle,matrixOf,reply g hg]
  have h := ProbOracleComp.runWith_map_state (honest g u v) O' rep step B []
  rw [reduce,ProbOracleComp.runWith_map,ProbOracleComp.runWith_simulate]
  change _ ≤ (PMF.map _ (ProbOracleComp.runWith O' B (rep []))).toOuterMeasure _
  rw [← h,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  apply MeasureTheory.OuterMeasure.mono
  rintro ⟨⟨m,z⟩,l⟩ ⟨hz,ht,ok⟩
  apply extract g hg u v m l (seen m l) hz ht _ z ok
  intro x hx
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(m,x),List.mem_filter.mpr ⟨hx,by simp⟩,rfl⟩)

open Classical in
noncomputable def thresholdWin (g : G) (A : AType t M G q) :=
  (uniformOfFintype (Fin t → ZMod q)).bind fun u => (uniformOfFintype (M → ZMod q)).bind fun v =>
    (ProbOracleComp.runWith (honest g u v) (A (power g ∘ u) (power g ∘ v)) []).map fun z =>
      decide (success g u v z)

open Classical in
noncomputable def ordinaryWin (g : G)
    (B : (Fin t → G) → (M → G) → ProbOracleComp (fun _ : Mat q t M => G) (Mat q t M × G)) :=
  (uniformOfFintype (Fin t → ZMod q)).bind fun u => (uniformOfFintype (M → ZMod q)).bind fun v =>
    (ProbOracleComp.runWith (matrixOracle g u v) (B (power g ∘ u) (power g ∘ v)) []).map fun z =>
      decide (wins g u v z.2 z.1.1 z.1.2)

theorem security (g : G) (hg : g^q=1) (A : AType t M G q) :
    thresholdWin g A true ≤ ordinaryWin g (reduce A) true := by
  unfold thresholdWin ordinaryWin
  apply bind_apply_mono_on_support
  intro u _
  apply bind_apply_mono_on_support
  intro v _
  rw [← PMF.toOuterMeasure_apply_singleton,← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  simpa only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq] using fixed g hg u v A

end Foundations.ThresholdGapAdaptiveDH
