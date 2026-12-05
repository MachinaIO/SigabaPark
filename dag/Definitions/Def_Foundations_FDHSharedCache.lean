import Definitions.Def_Foundations_ROMKDFRecorderCost
import Definitions.Def_Foundations_PKE_OneCCAtoCCA
import Definitions.Def_Foundations_FDHNativeRelay

/-! # Closed two-port simulator with one lazy random-function table
The adversary may adaptively interleave two kinds of read requests. Both are
implemented by the same bounded tape hash handler and serialized store. -/
namespace Foundations.FDHSharedCache
open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib Turing ROM ROMKDF
open GGMRoutine CacheEncoding
noncomputable def node (L E : ℕ) (M : Machine) := routM L E M (tT L E M)

private theorem node_runs {σ : Type} (L E : ℕ) (M : Machine) (en : σ → Word)
    (F : Word → σ → PMF (Word × σ)) (q : Word) (s : σ) (hq : q.length≤L) (he : (en s).length≤E)
    (hlaw : M.run (encodeTuple [q,en s]) = (F q s).map (fun z => encodeTuple [z.1,en z.2])) :
    (node L E M).Runs (layout q [] (en s)) ((F q s).map fun z => layout q z.1 (en z.2)) := by
  have h := runsIn_routM L E M (tT L E M) q (en s) he
  rw [List.take_of_length_le (hq.trans (Nat.le_succ _)),hlaw,PMF.map_comp] at h
  have key : (F q s).map ((fun w => EtMR.G M q (Prog.run (stC (NN L E M))
        (Function.update (vA q (en s)) 41 w))) ∘ fun z => encodeTuple [z.1,en z.2]) =
      (F q s).map (fun z => layout q z.1 (en z.2)) := by
    apply Probability.PMF.map_congr_on_support
    intro z hz
    have hw : encodeTuple [z.1,en z.2] ∈ (M.run (encodeTuple [q,en s])).support := by
      rw [hlaw]; exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
    have ht := ElGamalM.length_le_time_of_mem M _ _ hw
    rw [len_pair] at ht
    simp only [Function.comp_apply]
    rw [run_stC (NN L E M) _ _ z.1 (en z.2) (by unfold NN;omega) (by unfold NN;omega),← EtMR.layout_G]
  rw [key] at h
  exact h

theorem hash_law (h : ROM.Params) (A : Machine 2) (u : Word) :
    A.runWith (fun q => BoundedHost.hash h (A.time+1) q.2) u empty =
    A.runWith (fun q => ROM.hash h true q.2) u empty := by
  have bound := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time u).1
  have hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (A.machine.runOracle A.time u) A.time := bound.of_le fun q => by rcases q with _|_ <;> simp
  symm
  apply PKE.runWith_congr_budget _ _ (fun s => s.publicLog.length) (A.time+1) _ _ hb _ (by simp [empty])
  · intro q s lt; simp [BoundedHost.hash,lt]
  · intro q s r hr; simp [hash_logged h q.2 s r hr]

abbrev calls (A : Machine 2) := A.time+1
noncomputable def lookup (h : ROM.Params) (A : Machine 2) := HashHandler.machine h (calls A) A.time
def space (h : ROM.Params) (A : Machine 2) := storeCap h (calls A) A.time
noncomputable def ports (h : ROM.Params) (A : Machine 2) (_ : Fin 2) :=
  node A.time (space h A) (lookup h A)
noncomputable def clock (h : ROM.Params) (A : Machine 2) := tT A.time (space h A) (lookup h A)

theorem handles (h : ROM.Params) (A : Machine 2) :
    Handles A (ports h A) (fun q => BoundedHost.hash h (calls A) q.2)
      (enc (calls A)) (BoundedHost.Good h (calls A) A.time) (clock h A) h.outLen := by
  constructor
  · intro o; exact le_rfl
  · intro o q s hq ok
    exact node_runs A.time (space h A) (lookup h A) (enc (calls A))
      (fun w => BoundedHost.hash h (calls A) w) q s hq (size _ _ _ _ ok)
      (HashHandler.law h (calls A) A.time q s (hq.trans (Nat.le_succ _)) ok)
  · intro o q s hq ok r hr;exact BoundedHost.step h (calls A) A.time q s hq ok r hr

noncomputable def machine (h : ROM.Params) (A : Machine 2) :=
  A.inlineOracle (ports h A) (enc (calls A) empty) (clock h A) h.outLen

theorem law (h : ROM.Params) (A : Machine 2) (input : Word) : (machine h A).run input =
    (A.runWith (fun q => ROM.hash h true q.2) input empty).map Prod.fst := by
  rw [machine,Machine.run_inlineOracle _ _ _ _ _ _ _ (handles h A) empty (BoundedHost.initial ..),hash_law]
end Foundations.FDHSharedCache
