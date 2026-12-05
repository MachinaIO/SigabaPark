import Definitions.Def_Foundations_InputSubmit
import Definitions.Def_Foundations_InlineRelay
import Definitions.Def_Foundations_OPRFOneMoreBankScore

/-! # Prefixing a runtime receiver with a fixed bank-initialization port
The controller sends exactly T empty requests on its extra port, preserving
the receiver's original input and tapes. The final private state of the
initialization host is the initial state of the receiver. -/
namespace Foundations.OPRFOneMorePrefetchDriver
open SigabaNeo Cslib Turing MultiTapeMachine QFetch ROM
variable {k ops n : ℕ} {S σ : Type}

def phase (s : S) (i : Fin (n+1)) : Fin n ⊕ S :=
  if h : i.val=0 then .inr s else .inl ⟨i.val-1,by omega⟩

def tape (M : MultiTapePTM k Bool S (Fin ops)) (n : ℕ) :
    MultiTapePTM k Bool (Fin n ⊕ S) (Fin (ops+1)) where
  initial := phase M.initial (Fin.last n)
  tr q inp work ans bit := match q with
    | .inl i => .query (Fin.last ops) (phase M.initial i.castSucc)
    | .inr s => relab Sum.inr (M.tr s inp work (fun o => ans o.castSucc) bit)

noncomputable def machine (A : Machine ops) (n : ℕ) : Machine (ops+1) :=
  Machine.ofPTMOps (tape A.machine n) (n+A.time)

noncomputable def calls (O : Fin (ops+1) × Word → StateT σ PMF Word) :
    ℕ → σ → PMF σ
  | 0,s => PMF.pure s
  | i+1,s => (O (Fin.last ops,[]) s).bind (fun r => calls O i r.2)

def cfg (M : MultiTapePTM k Bool S (Fin ops)) (x : Word) (i : Fin (n+1)) (reply : Word) :
    Config k Bool (Fin n ⊕ S) (Fin (ops+1)) x :=
  ⟨⟨some (phase M.initial i),⟨1,by omega⟩,fun _ _ => none,fun _ => 0,[]⟩,liftL ⟨[],reply,0⟩ (fun _ => {})⟩

theorem receive (M : MultiTapePTM k Bool S (Fin ops)) (x : Word) (j : Fin n) (prev next : Word) :
    (cfg M x j.succ prev).receive (Fin.last ops) (phase M.initial j.castSucc) next = cfg M x j.castSucc next := by
  apply Config.ext
  · rfl
  · funext o
    refine Fin.lastCases ?_ (fun i => ?_) o <;> simp [cfg,Config.receive]

theorem prefixLaw (M : MultiTapePTM k Bool S (Fin ops)) (x : Word)
    (O : Fin (ops+1) × Word → StateT σ PMF Word) (T : ℕ) :
    ∀ (i : ℕ) (hi : i≤n) (prev : Word) (s : σ),
    (ProbOracleComp.runWith O ((tape M n).runOracleConfigFrom (i+T) (cfg M x ⟨i,by omega⟩ prev)) s).map (fun r => (r.1.tapes.output,r.2)) =
      (calls O i s).bind (fun st => (ProbOracleComp.runWith (fun q => O (q.1.castSucc,q.2))
        (M.runOracleConfigFrom T (M.initialConfig x)) st).map (fun r => (r.1.tapes.output,r.2))) := by
  intro i
  induction i with
  | zero =>
    intro hi prev s
    have h : cfg (n:=n) M x ⟨0,by omega⟩ prev = embC Sum.inr ⟨[],prev,0⟩ (M.initialConfig x) := by
      apply Config.ext
      · rfl
      · rfl
    rw [h,Nat.zero_add,lawA_relab Sum.inr _ M (tape M n) (fun _ _ _ _ _ => rfl) O,PMF.map_comp,calls,PMF.pure_bind]
    rfl
  | succ i ih =>
    intro hi prev s
    let j : Fin n := ⟨i,by omega⟩
    have state : (cfg M x j.succ prev).tapes.state=some (.inl j) := by simp [cfg,phase,j]
    change (ProbOracleComp.runWith O ((tape M n).runOracleConfigFrom (i+1+T) (cfg M x j.succ prev)) s).map _=_
    rw [show i+1+T=i+T+1 by omega,Relay.law_succ_query _ _ _ _ _ state (fun _ => rfl),PMF.map_bind,calls,PMF.bind_bind]
    have buf : ((cfg M x j.succ prev).channels (Fin.last ops)).queryBuffer=[] := by simp [cfg]
    rw [buf]
    apply congrArg (PMF.bind _);funext r
    rw [receive];exact ih (by omega) r.1 r.2

theorem run (A : Machine ops) (n : ℕ) (O : Fin (ops+1) × Word → StateT σ PMF Word) (x : Word) (s : σ) :
    (machine A n).runWith O x s=(calls O n s).bind (fun st => A.runWith (fun q => O (q.1.castSucc,q.2)) x st) := by
  have h : (tape A.machine n).initialConfig x=cfg A.machine x (Fin.last n) [] := by
    apply Config.ext
    · rfl
    · funext o
      refine Fin.lastCases ?_ (fun i => ?_) o <;> simp [cfg,MultiTapeMachine.initialConfig]
  rw [machine,Machine.runWith_ofPTMOps,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,h]
  have proj {α β : Type} (f : α → β) : Prod.map f (id : σ → σ) = fun z => (f z.1,z.2) := by
    funext z;cases z;rfl
  simpa only [Machine.runWith,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,proj,Fin.last] using
    prefixLaw (n:=n) A.machine x O A.time n le_rfl [] s

end Foundations.OPRFOneMorePrefetchDriver
