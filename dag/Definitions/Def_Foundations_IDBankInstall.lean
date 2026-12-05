import Definitions.Def_Foundations_IDBankRouting
import Definitions.Def_Foundations_Impl_GGM_RoutineMach
import Definitions.Def_Foundations_QFetchU
import SigabaNeoStd.Machines.Inline.InitPerQuery
/-! # Single-machine replay with a variable source word and challenge bank
One machine reads the entire initial state from its ordinary input. The hidden
channel fetches the source word; the other channel consumes the bounded bank. -/
namespace Foundations.IDBankInstall
open SigabaNeo SigabaNeo.Inline Cslib IDBankRouting IDNamedFork IDReplayNative
open Turing SigabaNeo.Tape SigabaNeo.Tape.Prog
open MRoutine GGMRoutine ShamirRoot
noncomputable def reserve (M : Machine) (n : ℕ) (h : M.tapes ≤ n) : Machine :=
  ⟨n,M.states,M.machine.extendTapes (Fin.castLEEmb h),M.time⟩

theorem run_reserve (M : Machine) (n : ℕ) (h : M.tapes ≤ n) (x : W) :
    (reserve M n h).run x = M.run x := by
  apply congrArg ProbComp.eval
  exact MultiTapeMachine.run_extendTapes M.machine (Fin.castLEEmb h)
    (fun choices => choices <$> ProbComp.uniform Bool)
    (fun _ _ => by rw [Functor.map_map];rfl) (fun o => o.elim0) M.time x

theorem typed {σ : Type} (V B : ℕ) (M : Machine) (q es : W) (he : es.length≤B)
    (F : PMF (W × σ)) (E : σ → W)
    (law : M.run (encodeTuple [q.take (V+1),es])=F.map (fun z => encodeTuple [z.1,E z.2])) :
    (routM V B M 0).RunsIn (tT V B M) (layout q [] es) (F.map (fun z => layout q z.1 (E z.2))) := by
  have run := runsIn_routM V B M 0 q es he
  rw [law,PMF.map_comp] at run
  have key : F.map ((fun w => EtMR.G M q (Prog.run (stC (NN V B M))
      (Function.update (vA (q.take (V+1)) es) 41 w))) ∘
        fun z : W × σ => encodeTuple [z.1,E z.2]) = F.map (fun z => layout q z.1 (E z.2)) := by
    rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    have mem : encodeTuple [y.1,E y.2] ∈ (M.run (encodeTuple [q.take (V+1),es])).support := by
      rw [law];exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
    have bound := MLoop.length_le_time_of_mem_run M _ _ mem
    rw [len_pair] at bound
    simp only [Function.comp_apply]
    rw [run_stC _ _ _ y.1 (E y.2) (by unfold NN;omega) (by unfold NN;omega),← EtMR.layout_G]
  rw [key] at run;exact run


noncomputable abbrev V (A : Machine 1) (U : ℕ) := (QFetchU.machine [] U A).time
noncomputable def tapes (L h : ℕ) := max (localStage L h 0).M.tapes (localStage L h 1).M.tapes
theorem fits (L h : ℕ) (o : Fin 2) : (localStage L h o).M.tapes≤tapes L h := by
  fin_cases o
  · exact le_max_left .. 
  · exact le_max_right ..
noncomputable def padded (L h : ℕ) (o : Fin 2) := reserve (localStage L h o).M (tapes L h) (fits L h o)
noncomputable def routines (v L h : ℕ) (o : Fin 2) : Routine (42+(tapes L h+tapes L h+1+2)+3) :=
  routM v L (padded L h o) 0
noncomputable def budget (v L h : ℕ) := max (tT v L (padded L h 0)) (tT v L (padded L h 1))
theorem time_le (v L h : ℕ) (o : Fin 2) : tT v L (padded L h o)≤budget v L h := by
  fin_cases o
  · exact le_max_left .. 
  · exact le_max_right ..
noncomputable def machine (A : Machine 1) (U r h : ℕ) :=
  let v := V A U
  let L := cap U v r h
  (QFetchU.machine [] U A).inlineOracleInit (routines v L h) [] L (budget v L h+0*2) (U+h)
theorem handles (A : Machine 1) (U r h : ℕ) :
    let v := V A U
    let L := cap U v r h
    HandlesP (QFetchU.machine [] U A) (routines v L h) (joint (h:=h)) enc (Inv U v r) (budget v L h) 0 (U+h) := by
  dsimp only
  constructor
  · intro o q s hq hs
    let v := V A U
    let L := cap U v r h
    have H := typed v L (padded L h o) q (enc s) (enc_le s hs)
      (joint (o,q) s) enc (by
      rw [padded,run_reserve,List.take_of_length_le (show q.length≤v+1 from Nat.le_succ_of_le hq)]
      exact local_run s hs o q hq)
    exact H.mono ((time_le v L h o).trans (Nat.le_add_right ..))
  · intro o q s hq hs z hz
    exact inv s hs o q hq z hz
theorem run (A : Machine 1) (U r h : ℕ) (s : S h) (hs : Inv U (V A U) r s) :
    (machine A U r h).run (enc s) =
      (A.runWith (fun q st => PMF.pure (next q.2 st)) s.1 s).map (fun z => pairOut z.1 (enc z.2)) := by
  rw [machine,Machine.run_inlineOracleInitP _ _ [] _ _ _ _ _ _ _ (handles A U r h)
    (fun s hi => enc_le s hi) s hs _ rfl]
  have fetch : joint (Fin.last 1,[]) s=PMF.pure (s.1,s) := rfl
  rw [QFetchU.machine_law [] U _ A s (by rw [fetch];intro z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;exact hs.1),
    fetch,PMF.pure_bind]
  congr 2
  funext q st
  obtain ⟨op,w⟩ := q
  fin_cases op
  rfl
end Foundations.IDBankInstall
