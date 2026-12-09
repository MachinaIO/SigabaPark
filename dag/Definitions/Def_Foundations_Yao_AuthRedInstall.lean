import Definitions.Def_Foundations_Yao_AuthRedChannels

/-! Install closed channel implementations on a shared bank of work tapes.
Reindexing preserves the clocked law on every input. -/
namespace Foundations.Yao.AuthRedInstall
open SigabaNeo SigabaNeo.Tape Garbling Cslib Turing MRoutine EtMR
abbrev W := List Bool

noncomputable def reserve (M : Machine) (n : ℕ) (h : M.tapes ≤ n) : Machine :=
  ⟨n,M.states,M.machine.extendTapes (Fin.castLEEmb h),M.time⟩

theorem run_reserve (M : Machine) (n : ℕ) (h : M.tapes ≤ n) (x : W) :
    (reserve M n h).run x = M.run x := by
  apply congrArg ProbComp.eval
  exact MultiTapeMachine.run_extendTapes M.machine (Fin.castLEEmb h)
    (fun choices => choices <$> ProbComp.uniform Bool)
    (fun _ _ => by rw [Functor.map_map];rfl) (fun o => o.elim0) M.time x

def tapes (ms : Fin 4 → Machine) := max (max (ms 0).tapes (ms 1).tapes) (max (ms 2).tapes (ms 3).tapes)
theorem fits (ms : Fin 4 → Machine) (i : Fin 4) : (ms i).tapes ≤ tapes ms := by
  fin_cases i <;> first | exact (le_max_left ..).trans (le_max_left ..) | exact (le_max_right ..).trans (le_max_left ..) | exact (le_max_left ..).trans (le_max_right ..) | exact (le_max_right ..).trans (le_max_right ..)

def clock {m : ℕ} (H : Fin 4 → Relay.FwdRoutine m 1) :=
  max (max (H 0).time (H 1).time) (max (H 2).time (H 3).time)
theorem time_le {m : ℕ} (H : Fin 4 → Relay.FwdRoutine m 1) (i : Fin 4) : (H i).time ≤ clock H := by
  fin_cases i <;> first | exact (le_max_left ..).trans (le_max_left ..) | exact (le_max_right ..).trans (le_max_left ..) | exact (le_max_left ..).trans (le_max_right ..) | exact (le_max_right ..).trans (le_max_right ..)

noncomputable def handlers (p : Params) (κ T : ℕ) (ms : Fin 4 → Machine)
    (width : Fin 4 → ℕ) (points : Fin 4 → List W) :
    Fin 4 → Relay.FwdRoutine (42+(tapes ms+tapes ms+1+2)+3) 1 :=
  fun i => AuthRedHandler.routine (reserve (ms i) (tapes ms) (fits ms i)) T (AuthRedChannel.bound p κ)
    (width i) (points i)

noncomputable def machine (p : Params) (κ : ℕ) (A : Machine 1) (ms : Fin 4 → Machine)
    (width : Fin 4 → ℕ) (points : Fin 4 → List W) :=
  let H := handlers p κ (AuthRedDriver.machine p κ A).time ms width points
  AuthRedInline.machine p κ A H (AuthRedChannel.encode p κ none) (clock H)

theorem law (p : Params) (k κ ι : ℕ) (A : Machine 1) (j : Fin (nW p)) (F : W → W → W)
    (ms : Fin 4 → Machine) (width : Fin 4 → ℕ) (points : Fin 4 → List W)
    (hw : ∀ i z, z ∈ points i → z.length = ι+3)
    (hms : ∀ (h : W → W) i q s, q.length ≤ (AuthRedDriver.machine p κ A).time → AuthRedInline.Valid p s →
      (ms i).run (encodeTuple [q,AuthRedChannel.encode p κ s ++ HostBatch.reply h (width i) (points i)]) =
        (AuthRedInline.localO p ι κ F j h (i,q) s).map fun r => encodeTuple [r.1,AuthRedChannel.encode p κ r.2]) :
    AuthReductionLaw p ι κ F k A (machine p κ A ms width points) j := by
  unfold machine
  apply AuthRedInline.law p k κ ι F A j _ (AuthRedChannel.encode p κ) _ (time_le _)
  intro h i q s hq hs
  apply AuthRedChannel.channel p ι κ F j h i _ _ _ _ (hw i) q s hq hs
  rw [run_reserve]
  exact hms h i q s hq hs

end Foundations.Yao.AuthRedInstall
