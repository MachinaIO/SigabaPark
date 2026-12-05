import Definitions.Def_Foundations_FSUniformSession
import Definitions.Def_Foundations_OutQuery
import Definitions.Def_Foundations_ThresholdOracleClock

/-! # Uniform-clock native client including the Fiat–Shamir final verifier
The adversary runs on its ordinary public hash port. On termination or timeout
the tape submits its complete output to a second port for parsing and the final
verifier lookup. The wrapper emits the returned candidate and preserves the
entire shared cache and both logs. -/
namespace Foundations.FSFinalPort
open Cslib SigabaNeo ROM FiatShamirROMSound FSHistorySound
open SigabaNeo.Tape.Prog Turing

def pack : Candidate → Word
  | none => []
  | some (y,t,z,d) => encodeTuple [y,t,z,d]

def cap (h : ROM.Params) (A : Machine 1) := 8*(FSSessionBounds.room h A)+4

noncomputable def service (h : ROM.Params) (A : Machine 1) (q : Fin 2 × Word) : ROM.Game Word :=
  if q.1=0 then O h (0,q.2) else fun s =>
    (ProbOracleComp.runWith (O h) (FSNativeSession.finish q.2) s).map fun r => ((pack r.1).take (cap h A),r.2)

noncomputable def machine (h : ROM.Params) (A : Machine 1) :=
  OutQ.outQuery (ThresholdOracleClock.machine A) (cap h A)

theorem packed_bound (h : ROM.Params) (A : Machine 1) (x : Word) (r : Candidate × ROM.State)
    (hr : r ∈ (execution h A x).support) : (pack r.1).length≤cap h A := by
  have b := FSSessionBounds.fields h A x [] [] (Nat.zero_le _) (Nat.zero_le _) r hr
  cases e : r.1 with
  | none => simp [e,pack]
  | some out =>
    obtain ⟨y,t,z,d⟩ := out
    rw [e] at b
    have hy := b y (by simp [FSSessionReplyTape.fields])
    have ht := b t (by simp [FSSessionReplyTape.fields])
    have hz := b z (by simp [FSSessionReplyTape.fields])
    have hd := b d (by simp [FSSessionReplyTape.fields])
    simp [pack,cap,encodeTuple_cons,encodeTuple_nil];omega

theorem law (h : ROM.Params) (A : Machine 1) (x : Word) :
    (machine h A).runWith (service h A) x empty =
    (execution h A x).map (fun r => (pack r.1,r.2)) := by
  have hash : (fun q : Fin 1 × Word => service h A (q.1.castSucc,q.2))=O h := by
    funext q; obtain ⟨o,w⟩ := q; obtain rfl : o=0 := Subsingleton.elim ..; rfl
  have last (w : Word) (s : ROM.State) : service h A (Fin.last 1,w) s =
      (ProbOracleComp.runWith (O h) (FSNativeSession.finish w) s).map
        (fun r => ((pack r.1).take (cap h A),r.2)) := rfl
  rw [machine,OutQ.runWith_outQuery _ _ _ _ _ (by rw [hash];exact ThresholdOracleClock.halts A (O h) x empty)
    (by intro w s r mem;rw [last,PMF.mem_support_map_iff] at mem;obtain ⟨_,_,rfl⟩ := mem;exact List.length_take_le ..),
    hash,ThresholdOracleClock.law]
  have truncate : ((execution h A x).map (fun r => ((pack r.1).take (cap h A),r.2))) =
      (execution h A x).map (fun r => (pack r.1,r.2)) := by
    apply Probability.PMF.map_congr_on_support;intro r hr
    rw [List.take_of_length_le (packed_bound h A x r hr)]
  rw [← truncate,execution,client,ProbOracleComp.runWith_bind,PMF.map_bind]
  rfl

theorem cost (h : ROM.Params) (A : Machine 1) :
    (machine h A).cost≤(cap h A+29)*(2*(A.time+2)^2*A.cost) :=
  (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A))
end Foundations.FSFinalPort
