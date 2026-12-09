import Definitions.Def_Foundations_ROMMixture
import Definitions.Def_Foundations_ROMKDF
import Definitions.Def_Foundations_ROMProgramming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-! # Query-list reduction for ROM key derivation (Boneh–Shoup Theorem 8.10)
The semantic list guesser runs the given clocked random-oracle adversary on leakage and an
independent uniform challenge and saves its public queries. Its host simulates the lazy table.
The reduction below is a probability bound; a clocked oracle-free implementation of this
simulating host is a separate computational obligation. -/
namespace Foundations.ROMKDF
open SigabaNeo ROM
open scoped ENNReal

/-- A scheme machine implements one hash evaluation, including its effect on the shared table. -/
def HashLaw (h : ROM.Params) (i : Implementation) : Prop :=
  ∀ x : Word, x.length ≤ h.maxInput →
    i.out1 h 0 (paramsWord h) [x] empty = ROM.hash h false x empty

abbrev Sample := (Word × Word) × Word
noncomputable def coins (h : ROM.Params) (d : Source) : PMF Sample :=
  d.bind fun r => (uniformWord h.outLen).map fun y => (r,y)

noncomputable def trial (h : ROM.Params) (A : Machine 1) (plant : Bool) (t : Sample) :=
  A.runWith (fun q => ROM.hash h true q.2) (encodeTuple [paramsWord h,t.1.2,t.2])
    (if plant then program (record false empty t.1.1) t.1.1 t.2 else empty)

noncomputable def simulatedList (h : ROM.Params) (A : Machine 1) (leak : Word) : PMF (List Word) :=
  (uniformWord h.outLen).bind fun y =>
    (A.runWith (fun q => ROM.hash h true q.2) (encodeTuple [paramsWord h,leak,y]) empty).map
      fun r => r.2.publicLog

noncomputable def listSuccess (h : ROM.Params) (A : Machine 1) (d : Source) :=
  prob (d.bind fun r => (simulatedList h A r.2).map fun l => (r.1,l))
    fun r => r.1 ∈ r.2

theorem experiment_mixture (h : ROM.Params) (i : Implementation) (d : Source)
    (valid : ValidSource h d) (law : HashLaw h i) (A : Machine 1) (ideal : Bool) :
    experiment h i d ideal A = (coins h d).bind (trial h A (!ideal)) := by
  unfold experiment coins
  rw [PMF.bind_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  cases ideal <;> simp only [Bool.false_eq_true,ite_false,ite_true,PMF.bind_map,Bool.not_true,
    Bool.not_false,trial]
  · rw [law r.1 (valid r hr),hash_fresh _ _ _ _ (valid r hr) rfl,PMF.bind_map]
    rfl
  · rfl

theorem advantage_le_list (h : ROM.Params) (i : Implementation) (d : Source)
    (valid : ValidSource h d) (law : HashLaw h i) (A : Machine 1) :
    |outputsOne (experiment h i d true A) - outputsOne (experiment h i d false A)| ≤
      listSuccess h A d := by
  let F := fun t => (trial h A false t).map Prod.fst
  let G := fun t => (trial h A true t).map Prod.fst
  let bad := fun t : Sample => (trial h A false t).toOuterMeasure {r | t.1.1 ∈ r.2.publicLog}
  have bound (t : Sample) (ht : t ∈ (coins h d).support) :
      |(F t [true]).toReal - (G t [true]).toReal| ≤ (bad t).toReal := by
    obtain ⟨r,hr,ht⟩ := (PMF.mem_support_bind_iff ..).mp ht
    obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact programming_difference h r.1 y _ (valid r hr) A
  have hp (b : Bool) :
      outputsOne (experiment h i d b A) =
        (((coins h d).bind (fun t => (trial h A (!b) t).map Prod.fst)) [true]).toReal := by
    rw [← PMF.map_bind,experiment_mixture h i d valid law A b]
    unfold outputsOne prob
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    rfl
  let view := trial h A false
  have mix := ROMMixture.average (coins h d) F G [true] view
    (fun t => {r | t.1.1 ∈ r.2.publicLog}) bound
  rw [hp true,hp false]
  apply mix.trans_eq
  let pack := fun r : Sample × (Word × ROM.State) => (r.1.1.1,r.2.2.publicLog)
  have joint : (((coins h d).bind fun t => (view t).map (t,·)).map pack) =
      d.bind (fun r => (simulatedList h A r.2).map fun l => (r.1,l)) := by
    simp [view,pack,coins,simulatedList,trial,PMF.map_bind,PMF.bind_bind,
      PMF.bind_map,PMF.map_comp,Function.comp_def]
  unfold listSuccess prob
  rw [← joint,PMF.toOuterMeasure_map_apply]
  rfl

theorem log_length (h : ROM.Params) (A : Machine 1) (input : Word) (Q : ℕ)
    (hq : (A.machine.runOracle A.time input).IsQueryBounded Q)
    (r : Word × ROM.State) (hr : r ∈ (A.runWith (fun q => ROM.hash h true q.2) input empty).support) :
    r.2.publicLog.length ≤ Q := by
  rcases r with ⟨a,t⟩
  change (a,t) ∈ (Cslib.OracleComp.interpret (Cslib.OracleComp.sumHandler
    (fun n => StateT.lift (σ := ROM.State) (Cslib.ProbComp.unifOracle n))
    (fun q : Fin 1 × Word => ROM.hash h true q.2)) (A.machine.runOracle A.time input) empty).support at hr
  rw [← Nat.zero_add Q]
  apply Cslib.OracleComp.IsCostBounded.measure_le hq _ (fun s => s.publicLog.length) _ hr
  intro q s a' t' ht
  cases q with
  | inl k =>
    change (a',t') ∈ (StateT.lift (Cslib.ProbComp.unifOracle k) s).support at ht
    simp only [StateT.lift,Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure,PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff,Prod.mk.injEq] at ht
    obtain ⟨_,_,_,rfl⟩ := ht
    simp
  | inr q =>
    have logged : t'.publicLog = q.2 :: s.publicLog := hash_logged h q.2 s (a',t') ht
    simp [logged]

theorem simulatedList_length (h : ROM.Params) (A : Machine 1) (leak : Word) (l : List Word)
    (hl : l ∈ (simulatedList h A leak).support) : l.length ≤ A.time := by
  obtain ⟨y,_,hy⟩ := (PMF.mem_support_bind_iff ..).mp hl
  obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact log_length h A _ _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1 r hr
end Foundations.ROMKDF
