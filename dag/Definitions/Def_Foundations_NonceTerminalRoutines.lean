import Definitions.Def_Foundations_NonceTerminalLocal

namespace Foundations.NonceTerminalRoutines
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing CSM NonceSealTape NonceTerminalLocal

noncomputable def core (A : Machine 1) (F : Machine) := OutQ.outQuery (ThresholdOracleClock.machine A) F.time
def span (D R : ℕ) (F : Machine) := D+R+F.time+1
noncomputable def tapes (n : ℕ) (F : Machine) :=
  max (NonceTerminalWire.passM n).tapes (max (NonceTerminalWire.afterM n).tapes (localM n F).tapes)
noncomputable def pad (n : ℕ) (F : Machine) := HashSignS.padM (tapes n F)
theorem tp (n : ℕ) (F : Machine) : (NonceTerminalWire.passM n).tapes ≤ (pad n F).tapes := Nat.le_max_left ..
theorem ta (n : ℕ) (F : Machine) : (NonceTerminalWire.afterM n).tapes ≤ (pad n F).tapes :=
  (Nat.le_max_left ..).trans (Nat.le_max_right ..)
theorem tl (n : ℕ) (F : Machine) : (localM n F).tapes ≤ (pad n F).tapes :=
  (Nat.le_max_right ..).trans (Nat.le_max_right ..)
noncomputable def space (n : ℕ) (F : Machine) :=
  4*nn (NonceRouteWorkspace.carrier n)+4+(NonceTerminalWire.passM n).cost+(NonceTerminalWire.afterM n).cost+(localM n F).cost
noncomputable def pass (D R : ℕ) (F : Machine) :=
  let n := span D R F
  ExchangeRoutine.routine (NonceRouteWorkspace.carrier n) (ops:=1) 0 (pad n F)
    (NonceTerminalWire.passM n) (NonceTerminalWire.afterM n) (tp ..) (ta ..) D R (space n F) false
noncomputable def terminal (D R : ℕ) (F : Machine) :=
  let n := span D R F
  LocalRoutine.routine (NonceRouteWorkspace.carrier n) 1 (pad n F) (localM n F) (tl ..) D (space n F) false

theorem pass_law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (D R : ℕ) (F : Machine)
    (q : W) (hq : q.length≤D) (hr : ∀ u, ∀ z ∈ (O (0,q) u).support,z.1.length≤R) :
    Relay.FwdRuns O (pass D R F) (Inline.layout q [] [])
      (fun u => (O (0,q) u).map (fun z => (Inline.layout q z.1 [],z.2))) := by
  let n := span D R F
  let C := NonceRouteWorkspace.carrier n
  let P := NonceTerminalWire.passM n
  let S := NonceTerminalWire.afterM n
  let B := space n F
  have hn : 4096*n ≤ nn C := by rw [show nn C = _ from NonceRouteWorkspace.width_eq n]; omega
  have hD : D+1≤n := by dsimp [n,span]; omega
  have hR : R≤n := by dsimp [n,span]; omega
  have cut : q.take (D+1)=q := List.take_of_length_le (by omega)
  have lim : CommitQuery.limit C R = R := Nat.min_eq_left (by omega)
  have hB : 4*nn C+4+P.cost+S.cost ≤ B := Nat.le_add_right ..
  have h := NonceRouteExchange.step C O 0 (pad n F) P S (tp ..) (ta ..) D R B q [] q [] (by omega)
    (by simp) (by omega) (by have := P.time_le_cost; omega) (by have := S.time_le_cost; omega)
    (by simp [LocalRoutine.input,cut,GGM.length_encodeTuple']; omega)
    (by simpa [P,LocalRoutine.input,cut] using NonceTerminalWire.pass_law n [] q (by simp) (by omega))
    (by omega) (by simp; omega) (fun a => PMF.pure (a.take R,([] : W))) (by
      intro a
      simpa only [S,lim,PMF.pure_map,encodeTuple_cons,encodeTuple_nil,List.append_nil] using
        NonceTerminalWire.after_law n (a.take R) ((List.length_take_le ..).trans hR)) (by
      intro a z hz
      obtain rfl : z=(a.take R,[]) := by simpa using hz
      have := List.length_take_le R a
      change (a.take R).length < nn C ∧ 0 < nn C; omega)
  convert h using 1 <;> try rfl
  funext u
  rw [← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro z hz
  cases z with
  | mk a v => simp [List.take_of_length_le (hr u (a,v) hz),Function.comp_def]

theorem terminal_law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (D R : ℕ) (F : Machine)
    (q : W) (hq : q.length≤D) :
    Relay.FwdRuns O (terminal D R F) (Inline.layout q [] [])
      (fun u => (F.run q).map (fun z => (Inline.layout q z [],u))) := by
  let n := span D R F
  let C := NonceRouteWorkspace.carrier n
  let X := localM n F
  let B := space n F
  have hn : 4096*n ≤ nn C := by rw [show nn C = _ from NonceRouteWorkspace.width_eq n]; omega
  have hD : D+1≤n := by dsimp [n,span]; omega
  have hF : F.time≤n := by dsimp [n,span]; omega
  have hB : 4*nn C+4+X.cost ≤ B := by dsimp [B,space,X,C]; omega
  have cut : q.take (D+1)=q := List.take_of_length_le (by omega)
  have h := LocalRoutine.runs_step C O (pad n F) X (tl ..) D B q [] (by omega) (by simp) (by omega)
    (by have := X.time_le_cost; omega) (by simp [LocalRoutine.input,cut,GGM.length_encodeTuple']; omega)
    ((F.run q).map fun w => (w,([] : W))) (by
      simpa [X,LocalRoutine.input,cut,PMF.map_comp,Function.comp_def] using local_run n F q (by omega) hF)
    (by intro z hz; obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        have := ElGamalM.length_le_time_of_mem F q w hw
        change w.length < nn C ∧ 0 < nn C; omega)
  simpa only [terminal,PMF.map_comp,Function.comp_def] using h

end Foundations.NonceTerminalRoutines
