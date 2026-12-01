import Definitions.Def_Foundations_FDHNativeSignature
import Definitions.Def_Foundations_GlueP_Bounded
/-! # Single ROM query on arbitrarily long native verification inputs
The front end reads a bounded prefix and saves it across the hash query.
An additional input cell distinguishes every overlong request. -/
namespace Foundations.FDHVerificationCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM FDHRuntimeWires IDHostCircuit
open GlueP GGMHM
noncomputable def copy (T : ℕ) := boundedM (.prim (.copy 41 0)) T
noncomputable def first (T w : ℕ) :=
  OutQ.outQuery (ThresholdOracleClock.machine (copy T)) (2*w+2*(T+1)+2)
noncomputable def route := tupleW [field 2,raw]
noncomputable def machine (T w : ℕ) (P : Machine) :=
  let A := first T w
  let B := (SaltedSignatureReducer.driver A P).time
  SaltedSignatureReducer.machine A (route.gate B).M P (List.range (T+2)) w
theorem law {S : Type} (O : Fin 1 × Word → StateT S PMF Word) (T w : ℕ) (P : Machine)
    (x : Word) (s : S) :
    let v := x.take (T+1)
    (machine T w P).runWith O x s =
      (O (0,nth 2 v) s).bind (fun a => (P.run (encodeTuple [a.1.take w,v])).map (fun z => (z,a.2))) := by
  intro v
  let B := (SaltedSignatureReducer.driver (first T w) P).time
  let draw := fun u : Word => PMF.pure (nth 2 u,u)
  let J := SaltedForwardMachine.joint O draw (List.range (T+2)) w
  have prep (q : Word) (hq : q.length≤B) : (route.gate B).M.run q=
    (draw q).map (fun z => encodeTuple [z.1,z.2]) := by
    let d : FDHRuntimeWires.input.D B := ⟨q,hq⟩
    apply (route.run B d).trans
    simp [route,tuple_value,field,value_at,raw,IDHostCircuit.root,FDHRuntimeWires.input,d,draw]
  have cap (u : Word) (st : Unit × S) (r : Word × Unit × S) (hr : r∈(J (Fin.last 0,u) st).support) :
      r.1.length≤2*w+2*(T+1)+2 := by
    by_cases valid : u.length∈List.range (T+2)
    · simp only [J,SaltedForwardMachine.joint,valid,ite_true,draw,PMF.pure_bind] at hr
      obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      have hu := List.mem_range.mp valid
      have hw := List.length_take_le w a.1
      simp [PRFMAC.length_two];omega
    · simp [J,SaltedForwardMachine.joint,valid] at hr;simp [hr]
  have copied : (copy T).run x=PMF.pure v := by
    rw [copy,run_boundedM _ (show (Prog.prim (.copy (41:Fin 42) 0)).LoopFree from trivial)
      (show (Prog.prim (.copy (41:Fin 42) 0)).CoinFree from rfl)]
    simp [run_prim,Prim.apply,inputStore,v]
  have valid : v.length∈List.range (T+2) := List.mem_range.mpr (Nat.lt_succ_of_le (List.length_take_le ..))
  rw [machine,SaltedSignatureReducer.composed O _ _ _ draw _ _ prep,first,
    OutQ.runWith_outQuery _ _ J _ _ (ThresholdOracleClock.halts _ _ _ _) cap,
    ThresholdOracleClock.law,LamportR.runWith_closed,copied,PMF.pure_map,PMF.pure_bind]
  simp only [J,SaltedForwardMachine.joint,valid,ite_true,draw,PMF.pure_bind,PMF.bind_map]
  rfl
end Foundations.FDHVerificationCall
