import Definitions.Def_Foundations_NonceTerminalRoutines
import Definitions.Def_Foundations_FeistelHybridSecurity

namespace Foundations.FeistelSinglePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing CSM NonceSealTape NonceTerminalLocal

theorem slot (v : Fin 3 → ℕ) (j : Fin 3) : v j≤∑ i,v i :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

def span (D R : ℕ) (F : Fin 3 → Machine) := D+R+(∑ i,(F i).time)+1
noncomputable def tapes (n : ℕ) (F : Fin 3 → Machine) :=
  (NonceTerminalWire.passM n).tapes + (NonceTerminalWire.afterM n).tapes + ∑ i,(localM n (F i)).tapes
noncomputable def pad (n : ℕ) (F : Fin 3 → Machine) := HashSignS.padM (tapes n F)
theorem tp (n : ℕ) (F : Fin 3 → Machine) : (NonceTerminalWire.passM n).tapes≤(pad n F).tapes := by
  change _≤tapes n F;unfold tapes;omega
theorem ta (n : ℕ) (F : Fin 3 → Machine) : (NonceTerminalWire.afterM n).tapes≤(pad n F).tapes := by
  change _≤tapes n F;unfold tapes;omega
theorem tl (n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) : (localM n (F j)).tapes≤(pad n F).tapes := by
  have := slot (fun i => (localM n (F i)).tapes) j
  change _≤tapes n F;unfold tapes;omega
noncomputable def space (n : ℕ) (F : Fin 3 → Machine) :=
  4*nn (NonceRouteWorkspace.carrier n)+4+(NonceTerminalWire.passM n).cost+(NonceTerminalWire.afterM n).cost+
    ∑ i,(localM n (F i)).cost
noncomputable def pass (D R : ℕ) (F : Fin 3 → Machine) :=
  let n := span D R F
  ExchangeRoutine.routine (NonceRouteWorkspace.carrier n) (ops:=1) 0 (pad n F)
    (NonceTerminalWire.passM n) (NonceTerminalWire.afterM n) (tp ..) (ta ..) D R (space n F) false
noncomputable def localPort (D R : ℕ) (F : Fin 3 → Machine) (j : Fin 3) :=
  let n := span D R F
  LocalRoutine.routine (NonceRouteWorkspace.carrier n) 1 (pad n F) (localM n (F j)) (tl ..) D (space n F) false

theorem pass_law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (D R : ℕ) (F : Fin 3 → Machine)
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
  have hB : 4*nn C+4+P.cost+S.cost ≤ B := by dsimp [B,space,P,S,C]; omega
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

theorem local_law (j : Fin 3) {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (D R : ℕ) (F : Fin 3 → Machine)
    (q : W) (hq : q.length≤D) :
    Relay.FwdRuns O (localPort D R F j) (Inline.layout q [] [])
      (fun u => ((F j).run q).map (fun z => (Inline.layout q z [],u))) := by
  let n := span D R F
  let C := NonceRouteWorkspace.carrier n
  let X := localM n (F j)
  let B := space n F
  have hn : 4096*n ≤ nn C := by rw [show nn C = _ from NonceRouteWorkspace.width_eq n]; omega
  have hD : D+1≤n := by dsimp [n,span]; omega
  have hF : (F j).time≤n := by have h := slot (fun i => (F i).time) j; dsimp [n,span]; omega
  have hB : 4*nn C+4+X.cost ≤ B := by have := slot (fun i => (localM n (F i)).cost) j; dsimp [B,space,X,C]; omega
  have cut : q.take (D+1)=q := List.take_of_length_le (by omega)
  have h := LocalRoutine.runs_step C O (pad n F) X (tl ..) D B q [] (by omega) (by simp) (by omega)
    (by have := X.time_le_cost; omega) (by simp [LocalRoutine.input,cut,GGM.length_encodeTuple']; omega)
    (((F j).run q).map fun w => (w,([] : W))) (by
      simpa [X,LocalRoutine.input,cut,PMF.map_comp,Function.comp_def] using local_run n (F j) q (by omega) hF)
    (by intro z hz; obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        have := ElGamalM.length_le_time_of_mem (F j) q w hw
        change w.length < nn C ∧ 0 < nn C; omega)
  simpa only [localPort,PMF.map_comp,Function.comp_def] using h

end Foundations.FeistelSinglePort
