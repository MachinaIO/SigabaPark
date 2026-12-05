import Definitions.Def_Foundations_Game
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-! # Shared bounded random oracle (Boneh–Shoup §8.10, pp. 328–333)

ROM security concerns the idealized experiment which samples the hash function. It gives
no security guarantee for a concrete hash. All scheme algorithms, the adversary and the
challenger use one table. Scheme machines have one channel; an adversary's last channel is H.
The logs count all submissions, including repeats and overlength queries. Overlength inputs
receive the empty word and leave the sampled function unchanged. The random table and logs
belong to the experiment. Machines pay their clock and transition-table description length.
-/
namespace Foundations.ROM
open SigabaNeo Cslib

abbrev Word := List Bool
abbrev Table := List (Word × Word)

structure Params where
  maxInput : ℕ
  outLen : ℕ

structure State where
  table : Table := []
  schemeLog : List Word := []
  publicLog : List Word := []

def empty : State := {}

abbrev Game (α : Type) := StateT State PMF α

/-- Overwrite a coordinate, leaving the query history unchanged. First occurrence wins. -/
def program (s : State) (x y : Word) : State := {s with table := (x,y)::s.table}

def record (isPublic : Bool) (s : State) (x : Word) : State :=
  if isPublic then {s with publicLog := x::s.publicLog}
  else {s with schemeLog := x::s.schemeLog}

noncomputable def hash (p : Params) (isPublic : Bool) (x : Word) : Game Word := fun s =>
  let t := record isPublic s x
  if x.length ≤ p.maxInput then
    (memoize (fun _ => uniformWord p.outLen) x s.table).map fun r => (r.1,{t with table := r.2})
  else PMF.pure ([],t)

theorem hash_hit (p : Params) (b : Bool) (x y : Word) (s : State)
    (valid : x.length ≤ p.maxInput) (hit : s.table.lookup x = some y) :
    hash p b x s = PMF.pure (y,record b s x) := by
  cases b <;> simp [hash,valid,memoize_of_some _ _ _ _ hit,record]

theorem hash_fresh (p : Params) (b : Bool) (x : Word) (s : State)
    (valid : x.length ≤ p.maxInput) (fresh : s.table.lookup x = none) :
    hash p b x s = (uniformWord p.outLen).map fun y => (y,program (record b s x) x y) := by
  cases b <;> simp [hash,valid,memoize_of_none _ _ _ fresh,record,program,
    PMF.map,PMF.bind_bind,Function.comp_def]

theorem hash_program (p : Params) (b : Bool) (s : State) (x y : Word)
    (valid : x.length ≤ p.maxInput) :
    hash p b x (program s x y) = PMF.pure (y,record b (program s x y) x) := by
  apply hash_hit _ _ _ _ _ valid
  simp [program,List.lookup]

/-- Typed replacement for the trusted oracle-free Impl, preserving algorithm arities and
determinism requirements. A ROM primitive can use the same signature as its plain version. -/
structure Impl {Alg : Type} (sig : Alg → AlgSig) where
  machine : Alg → Machine 1
  deterministic : ∀ a, (sig a).randomized = false → (machine a).Deterministic

noncomputable def Impl.run {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig)
    (p : Params) (a : Alg) (pw : Word) (xs : List Word) : Game (List Word) := fun s =>
  ((impl.machine a).runWith (fun q => hash p false q.2) (encodeTuple (pw::xs)) s).map
    (Prod.map (decodeTuple (sig a).outputs.length) id)

noncomputable def Impl.out1 {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig)
    (p : Params) (a : Alg) (pw : Word) (xs : List Word) : Game Word :=
  return (← impl.run p a pw xs).getD 0 []

def Impl.cost {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig) (calls : List Alg) : ℕ :=
  (calls.map (fun a => (impl.machine a).cost)).sum

/-- A ROM version of an existing primitive retains its parameter type, algorithm signature,
and proposition indices. The game author supplies the stateful interpretation of each
proposition and the original cost weights for the new oracle machines. -/
structure Lift (P : SigabaNeo.Primitive) where
  oracle : P.Params → Params
  prop : P.PropIndex → (p : P.Params) → Impl P.sig → Prop
  cost : P.Params → Impl P.sig → ℕ

/-- All ROM propositions at the concrete parameter. -/
def Lift.Satisfies {P : SigabaNeo.Primitive} (L : Lift P) (i : Impl P.sig) :=
  ∀ j, L.prop j P.params i

/-- The game-specific state is paired with ROM state. This embeds an algorithm call in any
challenger handler while preserving its game-specific state. -/
noncomputable def liftGame {σ α : Type} (m : Game α) : StateT (σ × State) PMF α :=
  fun s => (m s.2).map fun r => (r.1,s.1,r.2)

noncomputable def runAdversary {σ : Type} {ops : ℕ} (p : Params) (A : Machine (ops+1))
    (handler : Fin ops × Word → StateT (σ × State) PMF Word) (input : Word) :
    StateT (σ × State) PMF Word :=
  A.runWith (fun q => Fin.lastCases (liftGame (hash p true q.2)) (fun i => handler (i,q.2)) q.1) input

/-- The difference lemma on the joint execution of an actual clocked machine and its handlers. -/
theorem identicalUntilBad {ops : ℕ} {σ : Type} (A : Machine ops)
    (h₀ h₁ : Fin ops × Word → StateT σ PMF Word) (bad : σ → Prop)
    (agree : ProbOracleComp.IdenticalUntilBad h₀ h₁ bad) (x : Word) (s : σ) :
    |(((A.runWith h₀ x s).map Prod.fst) [true]).toReal -
      (((A.runWith h₁ x s).map Prod.fst) [true]).toReal| ≤
      prob (A.runWith h₀ x s) (fun r => bad r.2) :=
  agree.abs_sub_le (A.machine.runOracle A.time x) s (fun r => PMF.pure r.1) [true]

/-- An adaptive randomized client restricted to a finite injectively encoded domain sees
exactly an independently sampled table, even when its queries depend on previous replies. -/
theorem lazy_eq_eager {ι α : Type} [Fintype ι] [DecidableEq ι] (p : Params)
    (code : ι ↪ Word) (valid : ∀ i, (code i).length ≤ p.maxInput) (b : Bool)
    (P : ProbOracleComp (fun _ : ι => Word) α) :
    (ProbOracleComp.runWith (fun i => hash p b (code i)) P empty).map Prod.fst =
    (Probability.PMF.pi (fun _ : ι => Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))).bind
      (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun i => PMF.pure (List.ofFn (f i)))) P) := by
  have erase := ProbOracleComp.runWith_map_state (fun i => hash p b (code i))
    (fun i => memoize (fun _ => uniformWord p.outLen) (code i)) State.table
    (fun i s => by
      simp only [hash,valid,ite_true,PMF.map_comp]
      exact PMF.map_id _) P empty
  have output := congrArg (PMF.map Prod.fst) erase
  simp only [PMF.map_comp] at output
  rw [show (ProbOracleComp.runWith (fun i => hash p b (code i)) P empty).map Prod.fst =
    (ProbOracleComp.runWith (fun i => memoize (fun _ => uniformWord p.outLen) (code i)) P []).map
      Prod.fst from output]
  exact (RandomOracle.interpret_prob_eq_memoize_map code List.ofFn
    (fun _ => Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))
    (fun _ => uniformWord p.outLen) (fun _ => rfl) P).symm

end Foundations.ROM
