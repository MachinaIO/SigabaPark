import Definitions.Def_Foundations_DHROMInteractiveLog
import Definitions.Def_Foundations_FDHNativeRelay
import Definitions.Def_Foundations_DHROMLiveExtractionCost

/-! # Reachable transcript sizes for a mixed decision and hash adversary -/
namespace Foundations.DHROMMixedLogBound
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM ROMKDF DHROMDecisionHash Turing
theorem sizes {k : ℕ} {U : Type} (h : ROM.Params) (A : Machine (k+1))
    (O : Fin k × Word → StateT U PMF Word) (x : Word) (u : U) (r : Word × State × U)
    (hr : r∈(A.runWith (host (ROM.hash h true) O) x (empty,u)).support) :
    r.2.1.publicLog.length≤A.time ∧ (encodeTuple r.2.1.publicLog).length≤LogPort.cap A.time := by
  let H := host (ROM.hash h true) O
  let J := fun q : Fin (k+1) × Word => H (q.1,q.2.take A.time)
  have he := FDHNativeRelay.agree_calls A x H J (fun q hq => by dsimp [J];rw [List.take_of_length_le hq]) (empty,u)
  have hrJ : r∈(A.runWith J x (empty,u)).support := he ▸ hr
  let I := fun s : State × U => ∀ w∈s.1.publicLog,w.length≤A.time
  have inv : I r.2 := by
    apply ProbOracleComp.runWith_invariant J I _ (A.machine.runOracle A.time x) (empty,u) (by simp [I,empty]) _ _ hrJ
    intro q s good v t mem w hw
    have eq := DHROMInteractiveLog.nextLog h O (q.1,q.2.take A.time) s (v,t) mem
    change w∈t.1.publicLog at hw
    rw [show t.1.publicLog=_ from eq] at hw
    split at hw
    · rcases List.mem_cons.mp hw with rfl | old
      · exact List.length_take_le ..
      · exact good _ old
    · exact good _ hw
  have len : r.2.1.publicLog.length≤(empty.publicLog.length + A.time) := by
    apply OracleComp.IsCostBounded.measure_le (MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
      (OracleComp.sumHandler (fun n => StateT.lift (σ:=State × U) (ProbComp.unifOracle n)) H)
      (fun s : State × U => s.1.publicLog.length) _ hr
    intro q s z t mem
    cases q with
    | inl n =>
      change (z,t)∈(StateT.lift (ProbComp.unifOracle n) s).support at mem
      simp only [StateT.lift,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff,PMF.mem_support_pure_iff,Prod.mk.injEq] at mem
      obtain ⟨_,_,_,rfl⟩ := mem
      simp
    | inr q =>
      have eq := DHROMInteractiveLog.nextLog h O q s (z,t) mem
      change t.1.publicLog.length ≤ s.1.publicLog.length+1
      rw [show t.1.publicLog=_ from eq]
      split <;> simp
  simp only [empty,List.length_nil,Nat.zero_add] at len
  refine ⟨len,?_⟩
  have bound (xs : List Word) (ok : ∀ w∈xs,w.length≤A.time) :
      (encodeTuple xs).length≤xs.length*(2*A.time+1) := by
    induction xs with
    | nil => simp [encodeTuple_nil]
    | cons w ws ih =>
      have ht := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
      have hw := ok w (List.mem_cons_self ..)
      simp only [encodeTuple_cons,List.length_append,SigabaNeo.Tape.Prog.length_frame,List.length_cons,Nat.add_mul,one_mul]
      omega
  exact (bound _ inv).trans (Nat.mul_le_mul_right _ len)
end Foundations.DHROMMixedLogBound
