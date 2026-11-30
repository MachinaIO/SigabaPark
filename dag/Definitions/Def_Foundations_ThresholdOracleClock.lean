import Definitions.Def_Foundations_HaltKit

/-! # A halting wrapper for adaptive threshold-game adversaries

The simulator must regain control even when the adversary exhausts its budget
on a query. The countdown is in finite control and preserves all oracle replies.
-/
namespace Foundations.ThresholdOracleClock
open SigabaNeo SigabaNeo.Inline Cslib Turing MultiTapeMachine
variable {k ops : ℕ} {S σ : Type} {x : List Bool}

def stop {Q : Type} : Turing.Action k Bool Q := ⟨0,fun _ => (none,0),none,none⟩

def ptm (M : MultiTapePTM k Bool S (Fin ops)) (T : ℕ) :
    MultiTapePTM k Bool (S × Fin (T+1)) (Fin ops) where
  initial := (M.initial,⟨T,by omega⟩)
  tr q inp work ans coin :=
    let next := fun s : S => (s,(⟨q.2.val-1,by have := q.2.isLt;omega⟩ : Fin (T+1)))
    if q.2.val=0 then .step stop (fun _ => none) (fun _ => 0)
    else match M.tr q.1 inp work ans coin with
      | .step a sy mv => .step { a with state := a.state.map next } sy mv
      | .query o s => .query o (next s)

def embed {T : ℕ} (r : Fin (T+1)) (c : Config k Bool S (Fin ops) x) :=
  c.mapState (fun s => (s,r))

def halted (T : ℕ) (c : Config k Bool S (Fin ops) x) : Config k Bool (S × Fin (T+1)) (Fin ops) x :=
  ⟨{c.tapes with state := none},c.channels⟩

private theorem stop_step {T : ℕ} (r : Fin (T+1)) (c : Config k Bool S (Fin ops) x) :
    (embed r c).step stop (fun _ => none) (fun _ => 0) = halted T c := by
  refine Config.ext (Cfg.ext rfl ?_ ?_ ?_ ?_) ?_
  · exact moveInputPos_zero _
  · funext i z; simp [embed,halted,stop,Config.step,Turing.Action.apply,Cfg.mapState,Config.mapState]
  · funext i; simp [embed,halted,stop,Config.step,Turing.Action.apply,Cfg.mapState,Config.mapState]
  · simp [embed,halted,stop,Config.step,Turing.Action.apply,Cfg.mapState,Config.mapState]
  · funext o; cases h : c.channels o; simp [embed,halted,stop,Config.step,Config.mapState,h]

theorem simulate (M : MultiTapePTM k Bool S (Fin ops)) (T : ℕ)
    (O : Fin ops × List Bool → StateT σ PMF (List Bool)) :
    ∀ r (hr : r ≤ T) (c : Config k Bool S (Fin ops) x) (s : σ),
    ProbOracleComp.runWith O ((ptm M T).runOracleConfigFrom (r+1) (embed ⟨r,by omega⟩ c)) s =
      (ProbOracleComp.runWith O (M.runOracleConfigFrom r c) s).map (fun f => (halted T f.1,f.2)) := by
  intro r
  induction r with
  | zero =>
    intro hr c s
    rw [law_zero,PMF.pure_map]
    cases h : c.tapes.state with
    | none =>
      rw [law_halted _ _ _ _ _ (by simp [embed,Config.mapState,Cfg.mapState,h])]
      congr 2
      exact Config.ext (Cfg.ext (by simp [embed,halted,Config.mapState,Cfg.mapState,h]) rfl rfl rfl rfl) rfl
    | some q =>
      rw [law_succ_det (q:=(q,0)) (action:=stop) (symbol:=fun _ => none) (move:=fun _ => 0),
        stop_step,law_zero]
      · simp [embed,Config.mapState,Cfg.mapState,h]
      · intro bit; rfl
  | succ r ih =>
    intro hr c s
    let a : Fin (T+1) := ⟨r+1,by omega⟩
    let b : Fin (T+1) := ⟨r,by omega⟩
    cases h : c.tapes.state with
    | none =>
      rw [law_halted _ _ _ _ _ (by simp [embed,Config.mapState,Cfg.mapState,h]),
        law_halted _ _ _ _ _ h,PMF.pure_map]
      congr 2
      exact Config.ext (Cfg.ext (by simp [embed,halted,Config.mapState,Cfg.mapState,h]) rfl rfl rfl rfl) rfl
    | some q =>
      rw [law_succ_live (q:=(q,a)) _ _ _ _ _ (by simp [embed,Config.mapState,Cfg.mapState,h,a]),
        law_succ_live _ _ _ _ _ h,PMF.map_bind]
      congr 1
      funext bit
      change stepLaw _ _ _ _ _ (match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
        | .step ac sy mv => .step {ac with state:=ac.state.map (fun u => (u,b))} sy mv
        | .query o u => .query o (u,b)) = _
      cases ht : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step ac sy mv =>
        simp only [stepLaw]
        exact ih (by omega) (c.step ac sy mv) s
      | query o u =>
        simp only [stepLaw,PMF.map_bind]
        apply congrArg
        funext z
        exact ih (by omega) (c.receive o u z.1) z.2

noncomputable def machine (A : Machine ops) : Machine ops := Machine.ofPTMOps (ptm A.machine A.time) (A.time+1)

theorem law (A : Machine ops) (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ) :
    (machine A).runWith O x s = A.runWith O x s := by
  rw [machine,Machine.runWith_ofPTMOps,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,
    show (ptm A.machine A.time).initialConfig x = embed ⟨A.time,by omega⟩ (A.machine.initialConfig x) from rfl,
    simulate _ _ _ _ le_rfl,PMF.map_comp,OutQ.runWith_eq_map]
  rfl

theorem halts (A : Machine ops) (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ) :
    OutQ.Halts (machine A) O x s := by
  apply OutQ.halts_ofPTMOps
  intro f hf
  rw [show (ptm A.machine A.time).initialConfig x = embed ⟨A.time,by omega⟩ (A.machine.initialConfig x) from rfl,
    simulate _ _ _ _ le_rfl,PMF.mem_support_map_iff] at hf
  obtain ⟨_,_,rfl⟩ := hf
  rfl

theorem cost (A : Machine ops) : (machine A).cost ≤ 2*(A.time+2)^2*A.cost := by
  let t := A.time+1
  have hsize : Nat.size (A.states*t) ≤ Nat.size A.states + t := by
    exact (SigabaNeo.size_mul_le' ..).trans (Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) _)
  have he : Machine.entryBits A.tapes (A.states*t) ops ≤ (t+1)*Machine.entryBits A.tapes A.states ops := by
    unfold Machine.entryBits at *
    nlinarith
  have hd : (machine A).descLen ≤ t*(t+1)*A.descLen := by
    rw [machine,Machine.descLen_ofPTMOps,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    change 6*(A.states*t)*3^A.tapes*3^ops*Machine.entryBits A.tapes (A.states*t) ops ≤ _
    calc
      _ ≤ 6*(A.states*t)*3^A.tapes*3^ops*((t+1)*Machine.entryBits A.tapes A.states ops) :=
        Nat.mul_le_mul_left _ he
      _ = _ := by unfold Machine.descLen;ring
  have ht : (machine A).time=A.time+1 := rfl
  have hA := A.one_le_cost
  have hD : A.descLen ≤ A.cost := by unfold Machine.cost;omega
  have hlim : t*(t+1)*A.descLen ≤ (A.time+2)^2*A.cost := by
    apply Nat.mul_le_mul _ hD
    dsimp [t]; nlinarith
  have htl : A.time+1 ≤ (A.time+2)^2*A.cost := by
    exact le_trans (by nlinarith : A.time+1 ≤ (A.time+2)^2) (Nat.le_mul_of_pos_right _ hA)
  change (machine A).time+(machine A).descLen ≤ _
  rw [ht]
  linarith [hd.trans hlim,show 2*(A.time+2)^2*A.cost=2*((A.time+2)^2*A.cost) by ring]

end Foundations.ThresholdOracleClock
