import Definitions.Def_Foundations_FSMarkedTape

/-! # Native query dispatcher for Fiat–Shamir reductions
The guest receives the full answer returned at each of its original ports.
Two suffix bits identify whether the query is before, at, or after the
selected call of a designated port. The two writes occur after the guest
finishes its query, so a buffered request on a different port is safe.
The counter saturates; the control retains the guest coin across both writes. -/
namespace Foundations.FSPhaseDispatch
open Cslib SigabaNeo Turing MultiTapeMachine MultiTapePTM StopSim
abbrev W := List Bool
abbrev St (j : ℕ) (S : Type) := Fin (j+2) × Option (Bool × Bool) × S
def tag {j : ℕ} (r : Fin (j+2)) : W := [decide (r.val=1),decide (r.val=0)]
def next {ops j : ℕ} (port o : Fin ops) (r : Fin (j+2)) : Fin (j+2) :=
  if o=port then FSMarkedTape.down r else r
def pre {j : ℕ} {S : Type} (r : Fin (j+2)) (s : S) : St j S := (r,none,s)
def mid {j : ℕ} {S : Type} (r : Fin (j+2)) (bit phase : Bool) (s : S) : St j S := (r,some (bit,phase),s)

variable {k ops j : ℕ} {S σ : Type} {x : W}
abbrev Ins (k ops : ℕ) (S : Type) := MultiTapeMachine.Action k Bool S (Fin ops)
def write (i : Ins k ops S) (b : Bool) (o : Fin ops) : Option Bool :=
  match i with
  | .query p _ => if o=p then some b else none
  | .step .. => none

def tape (j : ℕ) (port : Fin ops) (M : MultiTapePTM k Bool S (Fin ops)) :
    MultiTapePTM k Bool (St j S) (Fin ops) where
  initial := pre ⟨j+1,by omega⟩ M.initial
  tr s i w a coin := match s.2.1 with
    | none => .step (FSMarkedTape.idle (mid s.1 coin false s.2.2))
        (write (M.tr s.2.2 i w a coin) (decide (s.1.val=1))) (fun _ => 0)
    | some (bit,false) => .step (FSMarkedTape.idle (mid s.1 bit true s.2.2))
        (write (M.tr s.2.2 i w a bit) (decide (s.1.val=0))) (fun _ => 0)
    | some (bit,true) => match M.tr s.2.2 i w a bit with
      | .step act sy mv => .step {act with state:=act.state.map (pre s.1)} sy mv
      | .query o q => .query o (pre (next port o s.1) q)

noncomputable def machine (j : ℕ) (port : Fin ops) (A : Machine ops) :=
  Machine.ofPTMOps (tape j port A.machine) (3*A.time)

noncomputable def host (j : ℕ) (port : Fin ops) (O : Fin ops × W → StateT σ PMF W)
    (q : Fin ops × W) (s : Fin (j+2) × σ) : PMF (W × Fin (j+2) × σ) :=
  (O (q.1,q.2++tag s.1) s.2).map (fun v => (v.1,next port q.1 s.1,v.2))

private def pad (c : Config k Bool S (Fin ops) x) (f : S → St j S) (d : Fin ops → W) :
    Config k Bool (St j S) (Fin ops) x :=
  {c.mapState f with channels := fun o => {c.channels o with queryBuffer := (c.channels o).queryBuffer ++ d o}}

private theorem pad_nil (c : Config k Bool S (Fin ops) x) (f : S → St j S) :
    pad c f (fun _ => [])=c.mapState f := by
  refine Config.ext ?_ ?_
  · rfl
  ·  funext o; simp [pad,Config.mapState]

private theorem idle_pad (c : Config k Bool S (Fin ops) x) (f g : S → St j S) (q : S)
    (hs : c.tapes.state=some q) (d : Fin ops → W) (wr : Fin ops → Option Bool) :
    (pad c f d).step (FSMarkedTape.idle (g q)) wr (fun _ => 0)=
      pad c g (fun o => d o ++ (wr o).toList) := by
  refine Config.ext (Cfg.ext ?_ ?_ ?_ ?_ ?_) ?_
  · simp [pad,Config.step,Config.mapState,Cfg.mapState,FSMarkedTape.idle,Turing.Action.apply,hs]
  · exact moveInputPos_zero _
  · funext i z; simp [pad,Config.step,Config.mapState,Cfg.mapState,FSMarkedTape.idle,Turing.Action.apply]
  · funext i; simp [pad,Config.step,Config.mapState,Cfg.mapState,FSMarkedTape.idle,Turing.Action.apply]
  · simp [pad,Config.step,Config.mapState,Cfg.mapState,FSMarkedTape.idle,Turing.Action.apply]
  · funext o; apply Channel.ext <;> simp [pad,Config.step,List.append_assoc]

private theorem consume (c : Config k Bool S (Fin ops) x) (f g : S → St j S) (p : Fin ops) (n : S)
    (v t : W) :
    (pad c f (fun o => if o=p then t else [])).receive p (g n) v=(c.receive p n v).mapState g := by
  refine Config.ext ?_ ?_
  · rfl
  · funext o; by_cases h : o=p <;> simp [pad,Config.receive,Config.mapState,Function.update_apply,h]

theorem simulate (port : Fin ops) (M : MultiTapePTM k Bool S (Fin ops))
    (O : Fin ops × W → StateT σ PMF W) (n : ℕ) (r : Fin (j+2)) (c : Config k Bool S (Fin ops) x) (s : σ) :
    ProbOracleComp.runWith O (progC (tape j port M) (3*n) (c.mapState (pre r))) s =
    (ProbOracleComp.runWith (host j port O) (progC M n c) (r,s)).map (fun v => (v.1,v.2.2)) := by
  induction n generalizing c s r with
  | zero => simp [progC_zero]
  | succ n ih =>
    cases hs : c.tapes.state with
    | none => rw [progC_halted _ _ _ (by simp [hs]),progC_halted _ _ _ hs];simp
    | some q =>
      rw [show 3*(n+1)=3*n+2+1 by omega,runWith_progC_succ O _ _ _ (pre r q) (by simp [hs]),
        runWith_progC_succ (host j port O) _ _ _ q hs,PMF.map_bind]
      apply congrArg (PMF.bind _);funext bit
      let i := M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit
      let a := write i (decide (r.val=1))
      let b := write i (decide (r.val=0))
      let d := fun o => (a o).toList
      let e := fun o => d o ++ (b o).toList
      let c1 := pad c (mid r bit false) d
      let c2 := pad c (mid r bit true) e
      have one : (c.mapState (pre r)).step (FSMarkedTape.idle (mid r bit false q)) a (fun _ => 0)=c1 := by
        rw [←pad_nil c (pre r),idle_pad _ _ (mid r bit false) _ hs];rfl
      have two : c1.step (FSMarkedTape.idle (mid r bit true q)) b (fun _ => 0)=c2 :=
        idle_pad _ _ _ _ hs _ _
      change ProbOracleComp.runWith O (progC _ (3*n+2) ((c.mapState (pre r)).step (FSMarkedTape.idle (mid r bit false q)) a (fun _ => 0))) s=_
      rw [one,runWith_progC_succ O _ _ _ (mid r bit false q) (by simp [c1,pad,hs])]
      change ((Probability.PMF.uniformOfFintype Bool).bind (fun _ => ProbOracleComp.runWith O
        (progC (tape j port M) (3*n+1) (c1.step (FSMarkedTape.idle (mid r bit true q)) b (fun _ => 0))) s))=_
      rw [PMF.bind_const,two,runWith_progC_succ O _ _ _ (mid r bit true q) (by simp [c2,pad,hs])]
      unfold runAfter stepO
      cases hi : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step act sy mv =>
        have he : e=fun _ => [] := by funext o; simp [e,d,a,b,i,hi,write]
        have ce : c2=c.mapState (mid r bit true) := by unfold c2;rw [he,pad_nil]
        rw [ce]
        have tr (z : Bool) : (tape j port M).tr (mid r bit true q) c.tapes.inputSymbol
            c.tapes.workTapeSymbols c.answerSymbols z = .step {act with state:=act.state.map (pre r)} sy mv := by
          simp [tape,mid,hi]
        simp only [show (c.mapState (mid r bit true)).tapes.inputSymbol=c.tapes.inputSymbol from rfl,
          show (c.mapState (mid r bit true)).tapes.workTapeSymbols=c.tapes.workTapeSymbols from rfl,
          show (c.mapState (mid r bit true)).answerSymbols=c.answerSymbols from rfl,tr,PMF.bind_const]
        exact ih r (c.step act sy mv) s
      | query o nx =>
        have he : e=fun p => if p=o then tag r else [] := by
          funext p;by_cases eq : p=o <;> simp [e,d,a,b,i,hi,write,eq,tag]
        have tr (z : Bool) : (tape j port M).tr (mid r bit true q) c2.tapes.inputSymbol
            c2.tapes.workTapeSymbols c2.answerSymbols z = .query o (pre (next port o r) nx) := by
          change (tape j port M).tr (mid r bit true q) c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols z=_
          simp [tape,mid,hi]
        simp only [tr,PMF.bind_const,host,PMF.bind_map,PMF.map_bind]
        have buf : (c2.channels o).queryBuffer=(c.channels o).queryBuffer++tag r := by simp [c2,pad,he]
        rw [buf];apply congrArg (PMF.bind _);funext v
        have rc : c2.receive o (pre (next port o r) nx) v.1=(c.receive o nx v.1).mapState (pre (next port o r)) := by
          unfold c2;rw [he,consume]
        rw [rc];exact ih _ _ _

theorem law (j : ℕ) (port : Fin ops) (A : Machine ops) (O : Fin ops × W → StateT σ PMF W) (w : W) (s : σ) :
    (machine j port A).runWith O w s =
      (A.runWith (host j port O) w (⟨j+1,by omega⟩,s)).map (fun v => (v.1,v.2.2)) := by
  rw [machine,Machine.runWith_ofPTMOps]
  exact simulate port A.machine O A.time ⟨j+1,by omega⟩ (A.machine.initialConfig w) s 

theorem cost (j : ℕ) (port : Fin ops) (A : Machine ops) : (machine j port A).cost ≤ 100*(j+2)^2*A.cost := by
  let t := 5*(j+2)
  have card : Fintype.card (St j (Fin A.states))=A.states*t := by simp [St,t];ring
  have sz : Nat.size (A.states*t) ≤ Nat.size A.states + t :=
    (SigabaNeo.size_mul_le' ..).trans (Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) _)
  have he : Machine.entryBits A.tapes (A.states*t) ops ≤ (t+1)*Machine.entryBits A.tapes A.states ops := by
    unfold Machine.entryBits at *; nlinarith
  have hd : (machine j port A).descLen ≤ t*(t+1)*A.descLen := by
    rw [machine,Machine.descLen_ofPTMOps,card]
    calc 6*(A.states*t)*3^A.tapes*3^ops*Machine.entryBits A.tapes (A.states*t) ops ≤
          6*(A.states*t)*3^A.tapes*3^ops*((t+1)*Machine.entryBits A.tapes A.states ops) := Nat.mul_le_mul_left _ he
         _ = _ := by unfold Machine.descLen;ring
  have hmul : t*(t+1) ≤ 100*(j+2)^2 := by unfold t;nlinarith
  have units : 3 ≤ 100*(j+2)^2 := by
    have h : 0<(j+2)^2 := by positivity
    omega
  change 3*A.time+(machine j port A).descLen≤_
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ units) (hd.trans (Nat.mul_le_mul_right _ hmul))).trans_eq (Nat.mul_add ..).symm
end Foundations.FSPhaseDispatch
