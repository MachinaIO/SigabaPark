import Definitions.Def_Foundations_RSARevealTranscriptAdvantage
import Definitions.Def_Foundations_RevealInversion
/-! # Exact serialization of an adaptive RSA reveal strategy
Every requested index goes through the runtime tape lookup. A marked row
aborts the strategy, while a revealed row is decoded at the public modulus.
The selected index and residue are returned in the native extractor format. -/
namespace Foundations.RSARevealStrategyWire
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RevealInversion
abbrev W := List Bool
abbrev Z (n : ℕ) := ZMod n
def row {n : ℕ} [NeZero n] (w : ℕ) (x : Option (Z n)) : W :=
  match x with | none => [] | some v => true::toBits w v.val
def answer {n : ℕ} (word : W) : Option (Z n) :=
  match word with | true::v => some (val v) | _ => none
def output {N n : ℕ} [NeZero n] (w : ℕ) (v : Fin N × Z n) := encodeTuple [unary v.1.val,toBits w v.2.val]
def parseOutput {N n : ℕ} [NeZero n] (w : ℕ) (v : Option ((Fin N × Z n) × Transcript (Fin N) (Z n))) : W :=
  (v.map (fun z => output w z.1)).getD []
noncomputable def play {N n : ℕ} [NeZero n] (w : ℕ) (A : Strategy (Fin N) (Z n) (Z n)) (ys : Fin N → Z n) :
    ℕ → Transcript (Fin N) (Z n) → ProbOracleComp (fun _ : Fin 1 × W => W) W
  | 0,_ => pure []
  | t+1,log => match A ys log with
    | .inr guess => pure (output w guess)
    | .inl i => do
      let raw ← ProbOracleComp.query (0,unary i.val)
      match answer raw with
      | none => pure []
      | some x => play w A ys t ((i,x)::log)

theorem getRow (xs : List W) (i j : ℕ) (hi : i<xs.length) :
    RSARevealRuntime.get (unary (j+i)) j xs=xs[i] := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons z zs ih =>
    cases i with
    | zero => simp [RSARevealRuntime.get]
    | succ i =>
      have ne : unary (j+(i+1))≠unary j := by intro h;have :=congrArg List.length h;simp [unary] at this
      rw [RSARevealRuntime.get,if_neg ne]
      exact (show j+(i+1)=j+1+i by omega) ▸ ih i (j+1) (by simpa using hi)

theorem correct {N n : ℕ} [NeZero n] (w : ℕ) (hw : n≤2^w) (A : Strategy (Fin N) (Z n) (Z n))
    (ys : Fin N → Z n) (o : Fin N → Option (Z n)) (t : ℕ) (log : Transcript (Fin N) (Z n)) :
    ProbOracleComp.runWith
      (fun (q : Fin 1 × W) (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 (List.ofFn (fun i=>row w (o i))),()))
      (play w A ys t log) ()=PMF.pure (parseOutput w (run A ys o t log),()) := by
  induction t generalizing log with
  | zero => simp [play,run,parseOutput,ProbOracleComp.runWith_pure]
  | succ t ih =>
    rw [play,run]
    cases e : A ys log with
    | inr guess => simp [parseOutput,ProbOracleComp.runWith_pure]
    | inl i =>
      have get := getRow (List.ofFn (fun i=>row w (o i))) i.val 0 (by simpa using i.isLt)
      simp only [Nat.zero_add,List.getElem_ofFn,Fin.eta] at get
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.pure_bind,get]
      cases eq : o i with
      | none => simp [row,answer,ProbOracleComp.runWith_pure,parseOutput]
      | some z =>
        have pos : z.val<2^w:=z.val_lt.trans_le hw
        simpa [row,answer,val_toBits,Nat.mod_eq_of_lt pos] using ih ((i,z)::log)
end Foundations.RSARevealStrategyWire
