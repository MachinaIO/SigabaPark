import Definitions.Def_Foundations_IDSerializedReplay
import Definitions.Def_Foundations_IDReplayController
/-! # A fixed-clock saved-coin replay machine on serialized inputs -/
namespace Foundations.IDReplayNative
open SigabaNeo Cslib Turing MultiTapeTM IDNamedFork IDNativeReplay
def clock (N : ℕ) := 13*(N+1)
abbrev ReadState := Unit ⊕ Bool ⊕ RewindWorkState
abbrev Fixed := ((ReadState ⊕ ReadState) ⊕ RewindState) ⊕ MarkWorkState
abbrev Control (n : ℕ) := Fixed ⊕ (Option Bool × Option (Fin n))
noncomputable def machine {ops : ℕ} (A : Machine ops) (N : ℕ) : Machine ops :=
  Machine.ofPTMOps (IDSerializedReplay.table A.machine) (clock N)
theorem run {ops : ℕ} {S : Type} (A : Machine ops) (N : ℕ)
    (o : Fin ops × W → StateT S PMF W) (x b : W) (s : S) (len : (IDPairLoader.outer b x).length≤N) :
    (machine A N).runWith o (IDPairLoader.outer b x) s=
      ProbOracleComp.runWith o (A.machine.runCoins (fun op w => ProbOracleComp.query (op,w)) b x) s := by
  rw [machine,Machine.runWith_ofPTMOps]
  let coin : ProbOracleComp (fun _ : Fin ops × W => W) Bool := ProbOracleComp.sample (ProbComp.uniform Bool)
  let query (op : Fin ops) (w : W) : ProbOracleComp (fun _ : Fin ops × W => W) W := ProbOracleComp.query (op,w)
  let handle := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o
  have hc (u : S) : (OracleComp.interpret handle coin).run u=(Probability.PMF.uniformOfFintype Bool).map (fun bit => (bit,u)) := by
    change ProbOracleComp.runWith o (ProbOracleComp.sample (ProbComp.uniform Bool)) u=_
    rw [ProbOracleComp.runWith_sample,ProbComp.eval_uniform]
  exact (IDSerializedReplay.execution A.machine coin query handle _ hc b x (clock N) (by
    simp [IDPairLoader.outer] at len ⊢;unfold clock;omega) s).1
/-- The preparation states are constant and the replay controller uses three copies of
the optional source state. The three extra work tapes multiply the description by a constant. -/
theorem uniform : ∃ K d : ℕ,∀ (A : Machine 1) (N : ℕ), (machine A N).cost≤K*(A.cost+N+1)^d := by
  let f := Fintype.card Fixed
  refine ⟨10000*(f+10)^2,3,?_⟩
  intro A N
  have one : 0<A.states := Fin.pos A.machine.initial
  have eb : 1≤Machine.entryBits A.tapes A.states 1 := by unfold Machine.entryBits;omega
  have desc : A.states*(3^A.tapes)≤A.cost := by
    calc
      _ = (1*A.states)*3^A.tapes*1*1 := by ring
      _ ≤ 6*A.states*3^A.tapes*3^1*Machine.entryBits A.tapes A.states 1 := by gcongr <;> decide
      _ ≤ _ := Nat.le_add_left _ _
  have hp : 0<3^A.tapes := by positivity
  have sc := (Nat.le_mul_of_pos_right A.states hp).trans desc
  have pc := (Nat.le_mul_of_pos_left (3^A.tapes) one).trans desc
  have tc : A.tapes≤A.cost := (Nat.lt_pow_self (a:=3) (n:=A.tapes) (by decide)).le.trans pc
  have ns : (machine A N).states=f+3*(A.states+1) := by
    change Fintype.card (Control A.states)=_
    simp [Control,f,Fintype.card_option,Fintype.card_prod]
  have tapes : (machine A N).tapes=A.tapes+3 := rfl
  have time : (machine A N).time=clock N := rfl
  rw [Machine.cost,time,Machine.descLen,ns,tapes,pow_add]
  unfold Machine.entryBits clock
  have sz : (f+3*(A.states+1)).size≤f+3*(A.states+1) := Nat.size_le.mpr Nat.lt_two_pow_self
  calc
    _ ≤ 13*(N+1)+6*(f+3*(A.cost+1))*(A.cost*27)*3*(4+4*(A.cost+3)+4+1+(f+3*(A.cost+1))) := by
      simp only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.size_one,pow_one]
      gcongr <;> omega
    _ ≤ _ := by ring_nf;omega
end Foundations.IDReplayNative
