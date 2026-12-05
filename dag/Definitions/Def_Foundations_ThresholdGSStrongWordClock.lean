import Definitions.Def_Foundations_ThresholdGSOracleSynchronization
import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_OPRFOneMoreTapeView

/-! # Clocked word interface to synchronized strong GS
Port zero hashes the input, port one decodes an LR request, and port two
decodes a ciphertext and associated data. Failed parses return the empty
word. Successful optional replies are explicitly tagged. -/
namespace Foundations.ThresholdGSStrongWordClock
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdGSOracleSynchronization
variable {G S : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

def reply {α : Type} (f : α → Word) : Option α → Word
  | none => []
  | some v => true :: f v

def ctWord (code : G → Word) (c : CT G) := encodeTuple [code c.1,c.2.1,code c.2.2.1,c.2.2.2]

noncomputable def request (code : G → Word) (parse : Word → Option G) (z : Fin 3 × Word) :
    ProbOracleComp (Repl G (Option G)) Word := do
  let (port,w) := z
  if port=0 then return ← ProbOracleComp.query (.inl w : Query G)
  if port=1 then
    match decodeArgs 3 w with
    | some [m,n,d] => return reply (ctWord code) (← ProbOracleComp.query (.inr (.inl (m,n,d)) : Query G))
    | _ => return []
  match decodeArgs 5 w with
  | some [v,e,u,p,d] =>
    match parse v,parse u with
    | some a,some b => return reply code (← ProbOracleComp.query (.inr (.inr ((a,e,b,p),d)) : Query G))
    | _,_ => return []
  | _ => return []

noncomputable def ports {T : Type} (O : (z : Query G) → StateT T PMF (Repl G (Option G) z))
    (code : G → Word) (parse : Word → Option G) (z : Fin 3 × Word) : StateT T PMF Word :=
  ProbOracleComp.runWith O (request code parse z)

theorem clocked (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word) (inv : S → Prop)
    (ok : Faithful H K inv) (g pk : G) (bit : Bool) (decrypt : G → G)
    (code : G → Word) (parse : Word → Option G) (A : Machine 3) (x : Word) (ban : Finset Word)
    (s : S) (hs : inv s) :
    let O := ports (ordinary I K g pk bit decrypt) code parse
    let T := ports (host I H g pk bit none (fun v => pure (some (decrypt v)))) code parse
    ((ThresholdOracleClock.machine A).runWith O x (ban,s)).map (fun r => (r.1,r.2.1)) =
      A.runWith T x ban ∧ OutQ.Halts (ThresholdOracleClock.machine A) O x (ban,s) ∧
      (ThresholdOracleClock.machine A).cost ≤ 2*(A.time+2)^2*A.cost := by
  intro O T
  refine ⟨?_,ThresholdOracleClock.halts A O x (ban,s),ThresholdOracleClock.cost _⟩
  rw [ThresholdOracleClock.law]
  have h := adaptive I H K inv ok g pk bit decrypt
    (ProbOracleComp.simulate (request code parse) (A.machine.runOracle A.time x)) ban s hs
  simp only [ProbOracleComp.runWith_simulate] at h
  unfold O T Machine.runWith ports
  exact h

end Foundations.ThresholdGSStrongWordClock
