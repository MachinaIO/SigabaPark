import Definitions.Def_Foundations_ThresholdGSNamespaceClock

/-! # Transcript transfer from one public hash to the two GS hash ports
The routing rule strips one leading true bit for a share query. Every other hash
word retains its original bytes. Both ciphertext operations retain their request
and response codecs, including rejection of malformed packets. -/
namespace Foundations.ThresholdGSHashDispatch
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdGSProofNamespace
open ThresholdGSSeparatedReduction
variable {G S : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

def route (z : Fin 3 × Word) : Fin 4 × Word :=
  if z.1=0 then match z.2 with
    | true::w => (0,w)
    | w => (1,w)
  else if z.1=1 then (2,z.2) else (3,z.2)

noncomputable def split (I : Suite G q) (H : Word → Word) (localH : Word → StateT S PMF Word)
    (g pk : G) (bit : Bool) (decrypt : G → G) (code : G → Word) (parse : Word → Option G)
    (z : Fin 4 × Word) (st : Finset Word × S) : PMF (Word × Finset Word × S) :=
  if z.1=0 then (localH z.2 st.2).map fun r => (r.1,st.1,r.2)
  else if z.1=1 then PMF.pure (H z.2,st)
  else ThresholdGSStrongWordClock.ports (external (suite I) H g pk bit decrypt) code parse
    (if z.1=2 then 1 else 2,z.2) st

theorem dispatch (I : Suite G q) (H : Word → Word) (localH : Word → StateT S PMF Word)
    (g pk : G) (bit : Bool) (decrypt : G → G) (code : G → Word) (parse : Word → Option G)
    (z : Fin 3 × Word) (st : Finset Word × S) :
    split I H localH g pk bit decrypt code parse (route z) st =
    ThresholdGSStrongWordClock.ports (ordinary (suite I) (combined H localH) g pk bit decrypt) code parse z st := by
  rw [ThresholdGSProofNamespace.ports]
  rcases z with ⟨i,w⟩
  rcases st with ⟨ban,s⟩
  fin_cases i
  · cases w with
    | nil => simp [route,split,ThresholdGSStrongWordClock.ports,ThresholdGSStrongWordClock.request,
        forward,external,host,ProbOracleComp.runWith_query] <;> erw [ProbOracleComp.runWith_query] <;> simp [forward,external,host] <;> rfl
    | cons b w => cases b <;> simp [route,split,ThresholdGSStrongWordClock.ports,ThresholdGSStrongWordClock.request,
        forward,external,host,ProbOracleComp.runWith_query] <;> erw [ProbOracleComp.runWith_query] <;> simp [forward,external,host] <;> rfl
  · simp [route,split,ThresholdGSStrongWordClock.ports,ThresholdGSStrongWordClock.request]
    split <;> simp [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,forward]
  · simp [route,split,ThresholdGSStrongWordClock.ports,ThresholdGSStrongWordClock.request]
    split <;> try rfl
    split <;> simp [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,forward]

theorem transcript (I : Suite G q) (H : Word → Word) (localH : Word → StateT S PMF Word)
    (g pk : G) (bit : Bool) (decrypt : G → G) (code : G → Word) (parse : Word → Option G)
    (A : Machine 3) (x : Word) (st : Finset Word × S) :
    let O := split I H localH g pk bit decrypt code parse
    ProbOracleComp.runWith O
      (ProbOracleComp.simulate (fun z => ProbOracleComp.query (route z)) (A.machine.runOracle A.time x)) st =
      A.runWith (ThresholdGSStrongWordClock.ports (ordinary (suite I) (combined H localH) g pk bit decrypt) code parse) x st := by
  intro O
  rw [ProbOracleComp.runWith_simulate]
  unfold Machine.runWith
  congr 1
  funext z s
  rw [ProbOracleComp.runWith_query]
  exact dispatch I H localH g pk bit decrypt code parse z s

end Foundations.ThresholdGSHashDispatch
