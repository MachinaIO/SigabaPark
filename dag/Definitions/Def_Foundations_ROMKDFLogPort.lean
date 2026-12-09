import Definitions.Def_Foundations_ROMKDFInputTape
import Definitions.Def_Foundations_ThresholdOracleClock
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr

/-! # Recovering the ROM query history when the adversary terminates
The clock wrapper regains control at adversary timeout. A final independent port
returns the entire framed log, bounded even on unreachable states to give the wrapper
a uniform output clock. On reachable states every query and the query count fit the
adversary's clock, so truncation preserves the complete word. -/
namespace Foundations.ROMKDF.LogPort
open SigabaNeo Cslib ROM Turing SigabaNeo.Tape.Prog

def cap (T : ℕ) := T*(2*T+1)

noncomputable def host (h : ROM.Params) (T : ℕ) (q : Fin 2 × Word) (s : ROM.State) :=
  if q.1=0 then ROM.hash h true q.2 s else PMF.pure ((encodeTuple s.publicLog).take (cap T),s)

noncomputable def machine (A : Machine 1) :=
  OutQ.outQuery (ThresholdOracleClock.machine A) (cap A.time)

private theorem agree {σ : Type} (A : Machine 1) (u : Word)
    (O J : Fin 1 × Word → StateT σ PMF Word) (h : ∀ q, q.2.length ≤ A.time → O q = J q)
    (s : σ) : A.runWith O u s = A.runWith J u s := by
  have hb := (MultiTapePTM.query_bounds_runOracle A.machine A.time u).2
  unfold Machine.runWith ProbOracleComp.runWith OracleComp.runWith
  apply congrFun
  let internal := fun n => StateT.lift (σ := σ) (ProbComp.unifOracle n)
  change OracleComp.interpret (OracleComp.sumHandler internal O) _ = OracleComp.interpret (OracleComp.sumHandler internal J) _
  apply OracleComp.QueriesSatisfy.interpret_congr hb
  intro q hq
  cases q with
  | inl _ => rfl
  | inr q => exact h q hq

theorem log_word_bound (h : ROM.Params) (A : Machine 1) (u : Word) (r : Word × ROM.State)
    (hr : r ∈ (A.runWith (fun q => ROM.hash h true q.2) u empty).support) :
    (encodeTuple r.2.publicLog).length ≤ cap A.time := by
  let J := fun q : Fin 1 × Word => ROM.hash h true (q.2.take A.time)
  have he := agree A u (fun q => ROM.hash h true q.2) J (fun q hq => by dsimp [J]; rw [List.take_of_length_le hq]) empty
  let I := fun s : ROM.State => ∀ w ∈ s.publicLog, w.length ≤ A.time
  have hrJ : r ∈ (A.runWith J u empty).support := he ▸ hr
  have hinv : I r.2 := by
    apply ProbOracleComp.runWith_invariant J I _ (A.machine.runOracle A.time u) empty
      (by simp [I,empty]) r.1 r.2 hrJ
    intro q st good a st' mem w hw
    rw [hash_logged h _ st (a,st') mem] at hw
    rcases List.mem_cons.mp hw with rfl|old
    · exact List.length_take_le ..
    · exact good _ old
  have len := log_length h A u A.time (MultiTapePTM.query_bounds_runOracle ..).1 r hr
  have sum (xs : List Word) (ok : ∀ w ∈ xs, w.length ≤ A.time) :
      (encodeTuple xs).length ≤ xs.length*(2*A.time+1) := by
    induction xs with
    | nil => simp [encodeTuple_nil]
    | cons w ws ih =>
      have ht := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
      have hw := ok w (List.mem_cons_self ..)
      simp only [encodeTuple_cons,List.length_append,length_frame,List.length_cons,Nat.add_mul,one_mul]
      omega
  exact (sum _ hinv).trans (Nat.mul_le_mul_right _ len)

theorem law (h : ROM.Params) (A : Machine 1) (u : Word) :
    ((machine A).runWith (host h A.time) u empty).map Prod.fst =
      (A.runWith (fun q => ROM.hash h true q.2) u empty).map (fun z => encodeTuple z.2.publicLog) := by
  let J := host h A.time
  have h0 : (fun q : Fin 1 × Word => J (q.1.castSucc,q.2)) = fun q => ROM.hash h true q.2 := by
    funext q; rcases q with ⟨o,w⟩; obtain rfl : o=0 := Subsingleton.elim ..; rfl
  have last (w : Word) (s : ROM.State) : J (Fin.last 1,w) s =
      PMF.pure ((encodeTuple s.publicLog).take (cap A.time),s) := rfl
  rw [machine,OutQ.runWith_outQuery _ _ J _ _ (by rw [h0]; exact ThresholdOracleClock.halts A _ u empty)
    (by intro w s r hr; rw [last,PMF.mem_support_pure_iff] at hr; subst r; exact List.length_take_le ..),
    h0,ThresholdOracleClock.law,PMF.map_bind,PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [last,PMF.pure_map,List.take_of_length_le (log_word_bound h A u r hr)]
  rfl

theorem cost (A : Machine 1) : (machine A).cost ≤ (cap A.time+29)*(2*(A.time+2)^2*A.cost) :=
  (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A))

end Foundations.ROMKDF.LogPort
