import Definitions.Def_Foundations_PasswordMoves
import Definitions.Def_Foundations_StopSim_Steps

/-! A closed machine on the encoded ID adversary input. Its extra tape holds the
current verifier-open buffer. Other channels always read a blank answer until
capture. A premature submission clears the buffer, and an enabled submission
rewinds it and writes it to the output. -/
namespace Foundations.PasswordCapture
open SigabaNeo Cslib Turing MultiTapeMachine StopSim
abbrev S (A : Machine 3) := Fin 7 × Fin A.states
def instruction (A : Machine 3) (j : Fin 7) (q : Fin A.states) (x : Option Bool)
    (r : Fin (A.tapes+1) → Option Bool) (b : Bool) :
    MultiTapeMachine.Action (A.tapes+1) Bool (S A) Empty :=
  let last := Fin.last A.tapes
  let move (work : Option (Option Bool)) (dir : SignType) (next : Fin 7) :=
    insS 0 (onT last work dir) none (some (next,q))
  match j.val with
  | 2 => move none (-1) 3
  | 3 => if r last = none then move none 1 0 else move (some none) (-1) 3
  | 4 => move none (-1) 5
  | 5 => if r last = none then move none 1 6 else move none (-1) 5
  | 6 => match r last with
    | none => insS 0 (onT last none 0) none none
    | some v => insS 0 (onT last none 1) (some v) (some (6,q))
  | _ =>
    match A.machine.tr q x (fun i => r i.castSucc) (fun _ => none) b with
    | .step a sy _ =>
      insS a.inputTape (Fin.lastCases ((sy 1).map some,if (sy 1).isSome then 1 else 0) a.workTapes)
        none (a.state.map fun t => (j,t))
    | .query o t =>
      insS 0 (fun _ => (none,0)) none (some (if o=1 then (if j=1 then 4 else 2)
        else if o=0 then 1 else j,t))

def core (A : Machine 3) : MultiTapePTM (A.tapes+1) Bool (S A) where
  initial := (0,A.machine.initial)
  tr s x r _ b := instruction A s.1 s.2 x r b

noncomputable def machine (A : Machine 3) := Machine.ofPTM (core A) (5*A.time+5)

theorem cost (A : Machine 3) : (machine A).cost ≤ 126*A.cost := by
  have hs := A.one_le_states'
  have hc := A.one_le_cost
  have sc : Nat.card (S A) = 7*A.states := by simp [S,Nat.card_eq_fintype_card]
  have hsz := SigabaNeo.size_mul_le' 7 A.states
  have h3 : Nat.size 7 = 3 := by decide
  have hb : Machine.entryBits (A.tapes+1) (7*A.states) 0 ≤ 2*Machine.entryBits A.tapes A.states 3 := by
    unfold Machine.entryBits; simp at *; omega
  have hd : (machine A).descLen ≤ 42*A.descLen := by
    change 6 * Nat.card (S A) * 3^(A.tapes+1) * 3^0 * Machine.entryBits (A.tapes+1) (Nat.card (S A)) 0 ≤ _
    rw [sc]
    calc _ ≤ 6*(7*A.states)*3^(A.tapes+1)*3^0*(2*Machine.entryBits A.tapes A.states 3) :=
            Nat.mul_le_mul_left _ hb
         _ ≤ _ := by unfold Machine.descLen; rw [pow_succ]; ring_nf; omega
  have ht : (machine A).time = 5*A.time+5 := rfl
  unfold Machine.cost at *; omega

theorem erase_path (A : Machine 3) (q : Fin A.states) {x : List Bool}
    (ip : Fin (x.length+2)) (F : Fin (A.tapes+1) → ℤ → Option Bool)
    (P : Fin (A.tapes+1) → ℤ) (out w : List Bool)
    (hF : F (Fin.last _) = tapeOfList w) (hP : P (Fin.last _) = w.length) :
    DetPath (core A) (fun _ => false) (w.length+2) (ncfg (some (2,q)) ip F P out)
      (ncfg (some (0,q)) ip (Function.update F (Fin.last _) fun _ => none)
          (Function.update P (Fin.last _) 0) out) :=
  erase_runs (core A) _ (Fin.last _) (2,q) (3,q) (0,q) rfl rfl (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) ip F P out w hF hP

theorem rewind_path (A : Machine 3) (q : Fin A.states) {x : List Bool}
    (ip : Fin (x.length+2)) (F : Fin (A.tapes+1) → ℤ → Option Bool)
    (P : Fin (A.tapes+1) → ℤ) (out w : List Bool)
    (hF : F (Fin.last _) = tapeOfList w) (hP : P (Fin.last _) = w.length) :
    DetPath (core A) (fun _ => false) (w.length+2) (ncfg (some (4,q)) ip F P out)
      (ncfg (some (6,q)) ip F (Function.update P (Fin.last _) 0) out) :=
  rewind_runs (core A) _ (Fin.last _) (4,q) (5,q) (6,q) rfl rfl (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) ip F P out w hF _ le_rfl hP

theorem emit_path (A : Machine 3) (q : Fin A.states) {x : List Bool}
    (ip : Fin (x.length+2)) (F : Fin (A.tapes+1) → ℤ → Option Bool)
    (P : Fin (A.tapes+1) → ℤ) (out w : List Bool)
    (hF : F (Fin.last _) = tapeOfList w) :
    DetPath (core A) (fun _ => false) (w.length+1)
      (ncfg (some (6,q)) ip F (Function.update P (Fin.last _) 0) out)
      (ncfg none ip F (Function.update P (Fin.last _) (w.length : ℤ)) (out++w)) := by
  let X := Fin.last A.tapes
  let pos (i : ℕ) := Function.update P X (i : ℤ)
  let cfg (i : ℕ) := ncfg (some (6,q) : Option (S A)) ip F (pos i) (out++w.take i)
  have hr := detPath_chain (core A) (fun _ => false) cfg w.length (fun j hj => by
    refine ⟨⟨(6,q),rfl,rfl⟩,fun b => ?_⟩
    have hs : F X (pos j X) = some w[j] := by simp [pos,X,hF,tapeOfList_ofNat,List.getElem?_eq_getElem hj]
    rw [show cfg j = ncfg (some (6,q)) ip F (pos j) (out++w.take j) from rfl,
      stepB_ncfg (core A) b _ _ _ _ _ 0 (onT X none 1) (some w[j]) (some (6,q)) (by
        change (match F X (pos j X) with | none => _ | some v => _) = _; rw [hs]),
      onT_F,onT_P]
    unfold cfg pos; rw [List.take_succ_eq_append_getElem hj]; simp only [Compose.upd,Function.update_self,Function.update_eq_self,Function.update_idem,moveInputPos_zero,Option.toList_some,List.append_assoc,Nat.cast_add,Nat.cast_one]; rfl)
  have hend : F X (pos w.length X) = none := by simp [pos,X,hF,tapeOfList_ofNat]
  have ht : DetPath (core A) (fun _ => false) 1 (cfg w.length)
      (ncfg none ip F (pos w.length) (out++w)) := by
    apply detPath_succ _ _ 0 _ _ _ (6,q) rfl rfl _ rfl
    intro b
    rw [show cfg w.length = ncfg (some (6,q)) ip F (pos w.length) (out++w.take w.length) from rfl,
      stepB_ncfg (core A) b _ _ _ _ _ 0 (onT X none 0) none none (by
        change (match F X (pos w.length X) with | none => _ | some v => _) = _; rw [hend]),
      onT_F,onT_P]
    simp [pos,Compose.upd]
  simpa [cfg,pos,X] using detPath_trans _ _ _ _ _ _ _ hr ht

open SigabaNeo.Tape SigabaNeo.Tape.Prog Turing.MultiTapeTM GlueP GGMHM ElGamalM
def inputP (p : ID.Params) (m : ℕ) : Prog 42 :=
  putW 41 (frame (ID.paramsWord p)) ⨾ frmN 41 0 m
noncomputable def inputMachine (p : ID.Params) (m : ℕ) := boundedM (inputP p m) m

theorem input_shape (p : ID.Params) (m : ℕ) : (inputP p m).LoopFree ∧ (inputP p m).CoinFree := by
  refine ⟨⟨loopFree_putW ..,lf_frmN ..⟩,?_⟩
  have h := coinFree_putW (41:Fin 42) (frame (ID.paramsWord p))
  have j := cf_frmN (41:Fin 42) 0 m
  simp only [Prog.CoinFree] at *; simp only [inputP,coinFreeB,h,j,Bool.true_and]

theorem input_run (p : ID.Params) (m : ℕ) (vk : List Bool) (hm : vk.length=m) :
    (inputMachine p m).run vk = PMF.pure (encodeTuple [ID.paramsWord p,vk]) := by
  rw [inputMachine,run_boundedM _ (input_shape ..).1 (input_shape ..).2,List.take_of_length_le (by omega),
    inputP,run_seq,run_putW,run_frmN (by decide) _ _ (by simp [inputStore,hm])]
  simp [encodeTuple_cons,encodeTuple_nil,inputStore]

noncomputable def inverter (p : ID.Params) (m : ℕ) (A : Machine 3) :=
  (inputMachine p m).andThenLin (machine A)
def factor (p : ID.Params) (m : ℕ) :=
  500000*(KM+6*3^42*65*241)*(m+(inputP p m).pcount+2)^2*126

theorem inverter_cost (p : ID.Params) (m : ℕ) (A : Machine 3) :
    (inverter p m A).cost ≤ factor p m * A.cost := by
  have h := cost_boundedM_le _ (input_shape p m).1 m
  calc
    _ ≤ _ := Machine.cost_andThenLin_le_mul .. 
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 500000 h) (cost A)
    _ = _ := by unfold factor; ring

end Foundations.PasswordCapture
