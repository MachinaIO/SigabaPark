import Definitions.Def_Foundations_DHROMPowerPacket

/-! # One native private hash call following a compiled coordinate producer
A clocked coordinate machine may have randomized or adversarially formed
inputs. The theorem preserves all ROM state, including oversized-query
records and repeated lookups. -/
namespace Foundations.DHROMHashCall
open SigabaNeo Cslib ROM
noncomputable def machine (h : ROM.Params) (M : Machine) :=
  OutQ.outQuery (ThresholdOracleClock.machine M) h.outLen

theorem bounded (h : ROM.Params) (w : Word) (s : State) (hs : ROMHashImpl.Sized h s)
    (r : Word × State) (hr : r∈(ROM.hash h false w s).support) :
    r.1.length≤h.outLen ∧ ROMHashImpl.Sized h r.2 := by
  by_cases len : w.length≤h.maxInput
  · have e := ROMHashImpl.reply_size h false w s len hs r hr
    exact ⟨e.1.le,e.2⟩
  · simp [ROM.hash,len] at hr
    subst r;exact ⟨Nat.zero_le _,hs⟩

theorem run (h : ROM.Params) (M : Machine) (input : Word) (s : State) (hs : ROMHashImpl.Sized h s) :
    (machine h M).runWith (fun q => ROM.hash h false q.2) input s =
      (M.run input).bind fun w => ROM.hash h false w s := by
  classical
  let O := fun q : Fin 1 × Word => ROM.hash h false q.2
  let C := fun (q : Fin 1 × Word) (u : State) => if ROMHashImpl.Sized h u then O q u else PMF.pure ([],u)
  have eq := ProbOracleComp.runWith_map_state_of_invariant O C id (ROMHashImpl.Sized h)
    (fun q u hu a z hz => (bounded h q.2 u hu (a,z) hz).2)
    (by intro q u hu;simp only [C,id_eq,hu,ite_true];exact PMF.map_id _)
    ((machine h M).machine.runOracle (machine h M).time input) s hs
  change ((machine h M).runWith O input s).map id=(machine h M).runWith C input s at eq
  rw [PMF.map_id] at eq
  rw [eq,machine,OutQ.runWith_outQuery _ _ C _ _ (ThresholdOracleClock.halts _ _ _ _) (by
    intro w u r hr;by_cases good : ROMHashImpl.Sized h u
    · exact (bounded h w u good r (by simpa [C,good,O] using hr)).1
    · simp [C,good] at hr;simp [hr]),ThresholdOracleClock.law,LamportR.runWith_closed,PMF.bind_map]
  simp [C,O,hs,Function.comp_def]
theorem cost (h : ROM.Params) (M : Machine) :
    (machine h M).cost≤(h.outLen+29)*(2*(M.time+2)^2*M.cost) :=
  (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost M))
end Foundations.DHROMHashCall
