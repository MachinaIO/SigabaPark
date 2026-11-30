import Definitions.Def_Foundations_ROMKDFHashHandler
import Definitions.Def_Foundations_ROMKDFReadHandler
import Definitions.Def_Foundations_ROMKDFSlotTape

/-! # Oracle-free KDF query recorder
The two closed service programs share one encoded cache in the oracle inliner.
The first handles adversarial hash calls and the second exports the log. The
randomized prefix preparer supplies the challenge without reading unbounded leakage. -/
namespace Foundations.ROMKDF.Recorder
open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib Turing ROM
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

noncomputable abbrev limit (A : Machine 1) := (LogPort.machine A).time
abbrev calls (A : Machine 1) := A.time+1

noncomputable def lookup (h : ROM.Params) (A : Machine 1) := HashHandler.machine h (calls A) (limit A)
noncomputable def read (h : ROM.Params) (A : Machine 1) := ReadHandler.machine h (calls A) (limit A) A.time
noncomputable def space (h : ROM.Params) (A : Machine 1) := storeCap h (calls A) (limit A)
noncomputable def ports (h : ROM.Params) (A : Machine 1) (o : Fin 2) :
    Routine (42+MRoutine.mTapes (lookup h A)+3) :=
  if o=0 then node (limit A) (space h A) (lookup h A) else node (limit A) (space h A) (read h A)

noncomputable def clock (h : ROM.Params) (A : Machine 1) :=
  tT (limit A) (space h A) (lookup h A) + tT (limit A) (space h A) (read h A)
noncomputable def replyCap (h : ROM.Params) (A : Machine 1) := h.outLen+LogPort.cap A.time

private theorem handles (h : ROM.Params) (A : Machine 1) :
    Handles (LogPort.machine A) (ports h A) (BoundedHost.host h (calls A) A.time)
      (enc (calls A)) (BoundedHost.Good h (calls A) (limit A)) (clock h A) (replyCap h A) := by
  constructor
  · intro o
    fin_cases o
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  · intro o q s hq ok
    fin_cases o
    · exact node_runs (limit A) (space h A) (lookup h A) (enc (calls A))
        (fun w => BoundedHost.hash h (calls A) w) q s hq (size _ _ _ _ ok)
        (HashHandler.law h (calls A) (limit A) q s (hq.trans (Nat.le_succ _)) ok)
    · apply node_runs (limit A) (space h A) (read h A) (enc (calls A))
        (fun _ st => PMF.pure ((log st).take (LogPort.cap A.time),st)) q s hq (size _ _ _ _ ok)
      rw [PMF.pure_map]
      exact ReadHandler.law h (calls A) (limit A) A.time q s (hq.trans (Nat.le_succ _)) ok
  · intro o q s hq ok r hr
    unfold BoundedHost.host at hr
    split at hr
    · obtain ⟨good,le⟩ := BoundedHost.step h (calls A) (limit A) q s hq ok r hr
      exact ⟨good,le.trans (Nat.le_add_right ..)⟩
    · rw [PMF.mem_support_pure_iff] at hr
      subst r; exact ⟨ok,(List.length_take_le ..).trans (Nat.le_add_left ..)⟩

noncomputable def core (h : ROM.Params) (A : Machine 1) :=
  (LogPort.machine A).inlineOracle (ports h A) (enc (calls A) empty) (clock h A) (replyCap h A)

noncomputable def machine (h : ROM.Params) (A : Machine 1) :=
  (InputTape.machine A.time h.outLen).andThenLin (core h A)

theorem records (h : ROM.Params) (A : Machine 1) : Records h A (machine h A) := by
  intro leak
  rw [machine,Machine.run_andThenLin,← InputTape.prepare_log,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext u
  rw [core,Machine.run_inlineOracle _ _ _ _ _ _ _ (handles h A) empty (BoundedHost.initial ..),
    BoundedHost.output,PMF.map_comp]
  rfl

end Foundations.ROMKDF.Recorder
