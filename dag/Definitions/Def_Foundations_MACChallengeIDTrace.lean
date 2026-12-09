import Definitions.Def_Foundations_SigChallengeIDLaws
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-! # Repeated challenges in the active identification games

Boneh–Shoup v0.6, Theorems 18.6 and 18.7. The auxiliary state records every
prover-respond request during probing, including malformed ones. Only an enabled
verifier opening after probing can set the replay flag. Erasing the auxiliary
state recovers the original machine experiment exactly.
-/
namespace Foundations.MACChallengeIDTrace
open SigabaNeo Cslib SigChallengeID

structure Trace where
  game : ID.GameState := {}
  past : Finset Word := ∅
  replay : Bool := false

noncomputable def second (w : Word) := (decodeTuple 2 w).getD 1 []

theorem second_pair (u c : Word) : second (encodeTuple [u,c]) = c := by
  unfold second
  rw [show 2 = [u,c].length from rfl,decodeTuple_encodeTuple]; rfl

noncomputable def record (atk : ID.Attack) (op : Fin 6) (req ans : Word) (s : Trace)
    (g : ID.GameState) : Trace :=
  ⟨g, if op=2 ∧ ¬s.game.impersonating then insert (second req) s.past else s.past,
    s.replay || decide (op=4 ∧ s.game.impersonating ∧ ID.mayOpenVerifier atk s.game ∧ second ans ∈ s.past)⟩

noncomputable def handle (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (vk sk : Word)
    (q : Fin atk.channels.length × Word) (s : Trace) : PMF (Word × Trace) :=
  let op := atk.channels.get q.1
  (ID.oracle p I atk vk sk (op,q.2) s.game).map (fun r => (r.1,record atk op q.2 r.1 s r.2))

noncomputable def experiment (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack)
    (A : Machine atk.channels.length) :=
  (ID.gen p I).bind (fun k => A.runWith (handle p I atk k.1 k.2)
    (encodeTuple [ID.paramsWord p,if atk.givesVk then k.1 else []]) ({} : Trace))

theorem erase (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (A : Machine atk.channels.length) :
    ID.exp p I atk A = (experiment p I atk A).map (fun r => (r.1,r.2.game)) := by
  rw [ID.exp,experiment,PMF.map_bind]
  congr 1; funext k
  apply Relay.runWith_stateMap (handle p I atk k.1 k.2) _ Trace.game _ _ ({} : Trace)
  intro q s
  simp [handle,PMF.map_comp,Function.comp_def,record]
  exact (PMF.map_id _).symm

private theorem growth (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (vk sk : Word)
    (q : Fin atk.channels.length × Word) (s : Trace) (x : Word × Trace)
    (hx : x ∈ (handle p I atk vk sk q s).support) : x.2.past.card ≤ s.past.card+1 := by
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  simp only [record]
  split
  · exact Finset.card_insert_le ..
  · omega

private theorem one_step (p : ID.Params) (I : Impl ID.sig) (n : ℕ)
    (fresh : ∀ vk t, ID.verify1 p I vk t = (uniformWord n).map (fun c => (c,c)))
    (atk : ID.Attack) (vk sk : Word) (q : Fin atk.channels.length × Word) (s : Trace)
    (hs : ¬s.replay = true) :
    (handle p I atk vk sk q s).toOuterMeasure {x | x.2.replay=true} ≤
      s.past.card * ((1 : ENNReal)/2^n) := by
  let op := atk.channels.get q.1
  have off : s.replay=false := Bool.eq_false_iff.mpr hs
  by_cases e : op=4 ∧ s.game.impersonating ∧ ID.mayOpenVerifier atk s.game
  · obtain ⟨hop,hi,ho⟩ := e
    unfold handle
    change ((ID.oracle p I atk vk sk (op,q.2) s.game).map _).toOuterMeasure _ ≤ _
    rw [hop]
    simp (config := {decide := true}) only [ID.oracle,ho,ite_true,ite_false,Prod.fst,Prod.snd]
    rw [fresh,PMF.map_comp,PMF.map_comp,PMF.toOuterMeasure_map_apply]
    apply le_trans (le_of_eq (congrArg (uniformWord n).toOuterMeasure (show _ = (s.past : Set Word) from ?_)))
      (BitString.toOuterMeasure_uniformList_finset_le n s.past)
    ext c
    simp [record,Function.comp_def,off,hi,ho,second_pair,op] at *
    aesop
  · have empty : (handle p I atk vk sk q s).toOuterMeasure {x | x.2.replay=true} = 0 := by
      apply (PMF.toOuterMeasure_apply_eq_zero_iff ..).2
      apply Set.disjoint_left.mpr
      intro x hx hb
      obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
      change (record atk op _ _ s _).replay=true at hb
      simp [record,off] at hb
      exact e ⟨hb.1,hb.2.1,hb.2.2.1⟩
    rw [empty]; exact zero_le

theorem machine_bound (p : ID.Params) (I : Impl ID.sig) (n : ℕ)
    (fresh : ∀ vk t, ID.verify1 p I vk t = (uniformWord n).map (fun c => (c,c)))
    (atk : ID.Attack) (A : Machine atk.channels.length) (vk sk input : Word) :
    (A.runWith (handle p I atk vk sk) input ({} : Trace)).toOuterMeasure {x | x.2.replay=true}
      ≤ (A.time.choose 2 : ℕ) * ((1 : ENNReal)/2^n) := by
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := handle p I atk vk sk) (bad := fun s => s.replay=true)
    (fun s => s.past.card) ((1 : ENNReal)/2^n)
    (one_step p I n fresh atk vk sk)
    (fun q s _ x hx _ => growth p I atk vk sk q s x hx)
    (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
    (s := ({} : Trace)) (by decide)
  simpa [Machine.runWith] using h

end Foundations.MACChallengeIDTrace

namespace Foundations.MACChallengeIDTrace
open SigabaNeo Cslib SigChallengeID

theorem replay_bound (p : ID.Params) (I : Impl ID.sig) (n : ℕ)
    (fresh : ∀ vk t, ID.verify1 p I vk t = (uniformWord n).map (fun c => (c,c)))
    (atk : ID.Attack) (A : Machine atk.channels.length) :
    (experiment p I atk A).toOuterMeasure {x | x.2.replay=true} ≤
      (A.time.choose 2 : ℕ) * ((1 : ENNReal)/2^n) := by
  rw [experiment,PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' k, (ID.gen p I) k * ((A.time.choose 2 : ℕ) * ((1 : ENNReal)/2^n)) := by
      apply tsum_le_tsum; intro k
      exact mul_le_mul' le_rfl (machine_bound p I n fresh atk A k.1 k.2 _)
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem win_split (p : ID.Params) (I : Impl ID.sig) (n : ℕ)
    (fresh : ∀ vk t, ID.verify1 p I vk t = (uniformWord n).map (fun c => (c,c)))
    (atk : ID.Attack) (A : Machine atk.channels.length) :
    (ID.exp p I atk A).toOuterMeasure {x | x.2.won=true} ≤
      (experiment p I atk A).toOuterMeasure {x | x.2.game.won=true ∧ x.2.replay=false} +
      (A.time.choose 2 : ℕ) * ((1 : ENNReal)/2^n) := by
  rw [erase,PMF.toOuterMeasure_map_apply]
  let μ := (experiment p I atk A).toOuterMeasure
  let good : Set (Word × Trace) := {x | x.2.game.won=true ∧ x.2.replay=false}
  let bad : Set (Word × Trace) := {x | x.2.replay=true}
  have sub : {x : Word × Trace | x.2.game.won=true} ⊆ good ∪ bad := by
    intro x hx
    cases h : x.2.replay
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr h
  exact (μ.mono sub).trans ((MeasureTheory.measure_union_le (μ := μ) good bad).trans
    (add_le_add le_rfl (replay_bound p I n fresh atk A)))

end Foundations.MACChallengeIDTrace
