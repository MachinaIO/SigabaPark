import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_SemanticGuess

/-! Select one of two oracle machines by a private coin. Finite control records
whether the selected machine has emitted exactly the word [true]. -/
namespace Foundations.FairOracleChoice
open SigabaNeo Cslib Turing MultiTapeMachine
variable {k ops : ℕ} {S : Bool → Type} {T : Bool → ℕ}

def flag (w : List Bool) : Fin 3 := if w=[] then 0 else if w=[true] then 1 else 2
def advance (v : Fin 3) : Option Bool → Fin 3
  | none => v
  | some b => if v=0 ∧ b=true then 1 else 2

theorem advance_flag (w : List Bool) (z : Option Bool) : advance (flag w) z=flag (w++z.toList) := by
  cases z with
  | none => simp [advance]
  | some b => cases w with
    | nil => cases b <;> rfl
    | cons a l => cases l <;> cases a <;> cases b <;> rfl

abbrev State (S : Bool → Type) (T : Bool → ℕ) := Option ((b : Bool) × (Option (S b) × Fin (T b+1) × Fin 3))
def tag (b : Bool) (q : Option (S b)) (r : Fin (T b+1)) (v : Fin 3) : State S T := some ⟨b,q,r,v⟩
def stay {Q : Type} (q : Option Q) (v : Option Bool) : Turing.Action k Bool Q := ⟨0,fun _ => (none,0),v,q⟩
def finish (b : Bool) (v : Fin 3) := decide (decide (v=1)=b)

def ptm (M : ∀ b,MultiTapePTM k Bool (S b) (Fin ops)) (T : Bool → ℕ) :
    MultiTapePTM k Bool (State S T) (Fin ops) where
  initial := none
  tr q inp work ans coin := match q with
    | none => .step (stay (some (tag coin (some (M coin).initial) ⟨T coin,by omega⟩ 0)) none) (fun _ => none) (fun _ => 0)
    | some ⟨b,q,r,v⟩ =>
      let stop := MultiTapeMachine.Action.step (stay none (some (finish b v))) (fun _ => none) (fun _ => 0)
      match q with
      | none => stop
      | some s => if r.val=0 then stop else
        let next := (⟨r.val-1,by have := r.isLt;omega⟩ : Fin (T b+1))
        match (M b).tr s inp work ans coin with
        | .step a sy mv => .step ⟨a.inputTape,a.workTapes,none,some (tag b a.state next (advance v a.output))⟩ sy mv
        | .query o u => .query o (tag b (some u) next v)

variable {x : List Bool}
def embed (b : Bool) (r : Fin (T b+1)) (c : Config k Bool (S b) (Fin ops) x) : Config k Bool (State S T) (Fin ops) x :=
  ⟨⟨some (tag b c.tapes.state r (flag c.tapes.output)),c.tapes.inputPos,c.tapes.workTapes,c.tapes.workTapePos,[]⟩,c.channels⟩
def finalCfg (b : Bool) (c : Config k Bool (S b) (Fin ops) x) : Config k Bool (State S T) (Fin ops) x :=
  ⟨⟨none,c.tapes.inputPos,c.tapes.workTapes,c.tapes.workTapePos,[finish b (flag c.tapes.output)]⟩,c.channels⟩

theorem end_step (b : Bool) (r : Fin (T b+1)) (c : Config k Bool (S b) (Fin ops) x) :
    (embed b r c).step (stay none (some (finish b (flag c.tapes.output)))) (fun _ => none) (fun _ => 0)=finalCfg b c := by
  refine Config.ext (Cfg.ext rfl ?_ ?_ ?_ rfl) ?_
  · exact moveInputPos_zero _
  · funext i z;simp [embed,finalCfg,stay,Config.step,Turing.Action.apply]
  · funext i;simp [embed,finalCfg,stay,Config.step,Turing.Action.apply]
  · funext o;cases h : c.channels o;simp [embed,finalCfg,Config.step,h]

theorem sim_step (b : Bool) (r r' : Fin (T b+1)) (c : Config k Bool (S b) (Fin ops) x)
    (a : Turing.Action k Bool (S b)) (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    (embed b r c).step ⟨a.inputTape,a.workTapes,none,some (tag b a.state r' (advance (flag c.tapes.output) a.output))⟩ sy mv =
      embed b r' (c.step a sy mv) := by
  rw [advance_flag]
  rfl

theorem sim (M : ∀ b,MultiTapePTM k Bool (S b) (Fin ops)) (T : Bool → ℕ)
    {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (b : Bool) (extra : ℕ) :
    ∀ r (hr : r≤T b) (c : Config k Bool (S b) (Fin ops) x) (s : σ),
    ProbOracleComp.runWith O ((ptm M T).runOracleConfigFrom (r+1+extra) (embed b ⟨r,by omega⟩ c)) s =
      (ProbOracleComp.runWith O ((M b).runOracleConfigFrom r c) s).map fun z => (finalCfg (T:=T) b z.1,z.2) := by
  intro r
  induction r with
  | zero =>
    intro hr c s
    rw [show 0+1+extra=extra+1 by omega,law_zero,PMF.pure_map]
    rw [law_succ_det (q:=tag b c.tapes.state 0 (flag c.tapes.output)) (action:=stay none (some (finish b (flag c.tapes.output))))
      (symbol:=fun _ => none) (move:=fun _ => 0),end_step,law_halted _ _ _ _ _ rfl]
    · rfl
    · intro coin;cases h : c.tapes.state <;> simp [ptm,tag,h]
  | succ r ih =>
    intro hr c s
    let a : Fin (T b+1) := ⟨r+1,by omega⟩
    let d : Fin (T b+1) := ⟨r,by omega⟩
    rw [show r+1+1+extra=(r+1+extra)+1 by omega]
    cases h : c.tapes.state with
    | none =>
      rw [law_halted _ _ _ _ _ h,PMF.pure_map,law_succ_det (q:=tag b none a (flag c.tapes.output))
        (action:=stay none (some (finish b (flag c.tapes.output)))) (symbol:=fun _ => none) (move:=fun _ => 0),
        end_step,law_halted _ _ _ _ _ rfl]
      · simp [embed,h,a]
      · intro coin;rfl
    | some q =>
      rw [law_succ_live (q:=tag b (some q) a (flag c.tapes.output)) _ _ _ _ _ (by simp [embed,h,a]),
        law_succ_live _ _ _ _ _ h,PMF.map_bind]
      congr 1
      funext coin
      change stepLaw _ _ _ _ _ (match (M b).tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols coin with
        | .step ac sy mv => .step ⟨ac.inputTape,ac.workTapes,none,some (tag b ac.state d (advance (flag c.tapes.output) ac.output))⟩ sy mv
        | .query o u => .query o (tag b (some u) d (flag c.tapes.output)))=_
      cases e : (M b).tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols coin with
      | step ac sy mv => simp only [stepLaw,sim_step];exact ih (by omega) _ _
      | query o u =>
        simp only [stepLaw,PMF.map_bind]
        apply congrArg
        funext z
        exact ih (by omega) (c.receive o u z.1) z.2

def ticks (T : Bool → ℕ) := max (T false) (T true)+2
noncomputable def machine [∀ b,Fintype (S b)] (M : ∀ b,MultiTapePTM k Bool (S b) (Fin ops)) (T : Bool → ℕ) :=
  Machine.ofPTMOps (ptm M T) (ticks T)

theorem start (M : ∀ b,MultiTapePTM k Bool (S b) (Fin ops)) (T : Bool → ℕ) (b : Bool) (x : List Bool) :
    ((ptm M T).initialConfig x).step (stay (some (tag b (some (M b).initial) ⟨T b,by omega⟩ 0)) none)
      (fun _ => none) (fun _ => 0) = embed b ⟨T b,by omega⟩ ((M b).initialConfig x) := by
  refine Config.ext (Cfg.ext rfl ?_ ?_ ?_ rfl) ?_
  · rfl
  · funext i z;simp [embed,stay,Config.step,Turing.Action.apply,MultiTapeMachine.initialConfig]
  · funext i;simp [embed,stay,Config.step,Turing.Action.apply,MultiTapeMachine.initialConfig]
  · funext o;rfl

theorem law [∀ b,Fintype (S b)] (M : ∀ b,MultiTapePTM k Bool (S b) (Fin ops)) (T : Bool → ℕ)
    {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ) :
    (machine M T).runWith O x s = (Probability.PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith O ((M b).runOracle (T b) x) s).map
        fun z => ([decide (decide (z.1=[true])=b)],z.2) := by
  rw [machine,Machine.runWith_ofPTMOps,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,
    ticks,law_succ_live _ _ _ _ _ rfl,PMF.map_bind]
  rw [ProbComp.eval_uniform]
  apply congrArg
  funext b
  change (ProbOracleComp.runWith O ((ptm M T).runOracleConfigFrom (max (T false) (T true)+1) _) s).map _=_
  rw [start]
  let extra := max (T false) (T true)-T b
  have time : max (T false) (T true)+1=T b+1+extra := by cases b <;> dsimp [extra] <;> omega
  rw [time,sim M T O b extra _ le_rfl,PMF.map_comp,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,PMF.map_comp]
  congr 1
  funext z
  change ([finish b (flag z.1.tapes.output)],z.2)=_
  have eq (w : List Bool) : decide (flag w=1)=decide (w=[true]) := by
    by_cases e : w=[] <;> by_cases f : w=[true] <;> simp_all [flag]
  simp [finish,eq,Function.comp_def]

def states (N T : Bool → ℕ) := (N true+1)*(T true+1)*3 + (N false+1)*(T false+1)*3 + 1
def budget (k ops : ℕ) (N T : Bool → ℕ) :=
  ticks T + 6*states N T*3^k*3^ops*Machine.entryBits k (states N T) ops
theorem cost [∀ b,Fintype (S b)] (M : ∀ b,MultiTapePTM k Bool (S b) (Fin ops)) (T : Bool → ℕ) :
    (machine M T).cost=budget k ops (fun b => Fintype.card (S b)) T := by
  have card : Fintype.card (State S T)=states (fun b => Fintype.card (S b)) T := by
    simp [State,states,Fintype.sum_bool,Nat.mul_assoc]
  rw [machine,Machine.cost,Machine.descLen_ofPTMOps,Machine.time_ofPTMOps,card]
  rfl
end Foundations.FairOracleChoice
