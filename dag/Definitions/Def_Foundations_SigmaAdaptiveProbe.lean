import Definitions.Def_Foundations_SigmaAdaptiveStop
import Definitions.Def_Foundations_SigmaOrRawCount

/-! A physical test for the stopping predicate: run the original machine on the
proposed private prefix, recover its hidden chronological log, and count framed
commitments. Empty commitments count. -/
namespace Foundations.SigmaAdaptiveProbe
open SigabaNeo Cslib IDNamedFork IDCompiledCost IDHostCircuit MerkleBounds ShamirRoot
open IDBankRouting (enc)
open IDChallengeBankTape (answers history)
def input : Input ℕ id where
  D := fun N => {w : List Bool // w.length≤N}
  word := fun _ w => w.val
  cap := id
  fits := fun _ w => w.property
  poly := linear fun _ => Nat.le_succ _
noncomputable def field := ((root input).atField 1).atField 2
noncomputable def source (i : Arg) := IDCompiledPass.machine i.A i.N i.r i.h
noncomputable def unpack (i : Arg) := LamportPostU.unpack (source i).cost
noncomputable def log (i : Arg) := field.gate (unpack i).cost
noncomputable def machine (i : Arg) := (source i).andThenLin ((unpack i).andThenLin
  ((log i).M.andThenLin (SigmaOrRawCount.stage (log i).bound i.r).M))
theorem run (i : Arg) (x bits : List Bool) (v : Fin i.r → C i.h)
    (cap : (IDPairLoader.outer bits x).length ≤ i.N) :
    let z := evaluate i.A x bits v
    (machine i).run (enc (IDPairLoader.outer bits x,List.ofFn v,[]))=PMF.pure (unary (min i.r z.2.length)) := by
  let z := evaluate i.A x bits v
  let src := IDPairLoader.outer bits x
  let after := enc (src,(List.ofFn v).drop z.2.length,z.2.take i.r)
  let a := enc (src,List.ofFn v,[])
  have sim : (source i).run a=PMF.pure (Inline.pairOut z.1 after) := IDCompiledPass.execution i.A i.N x bits v cap
  have lim := ElGamalM.length_le_time_of_mem (source i) a (Inline.pairOut z.1 after) (by rw [sim];simp)
  have un := LamportPostU.unpack_run (source i).cost z.1 after (lim.trans (source i).time_le_cost)
  change (unpack i).run _=_ at un
  let pair := encodeTuple [z.1,after]
  have lim2 := ElGamalM.length_le_time_of_mem (unpack i) _ pair (by rw [un];simp [pair])
  let xw : input.D (unpack i).cost := ⟨pair,lim2.trans (unpack i).time_le_cost⟩
  have val : field.value (unpack i).cost xw=history (z.2.take i.r) := by
    rw [field,value_at,value_at]
    change nth 2 (nth 1 (encodeTuple [z.1,after]))=_
    simp [after,enc,nth_tuple,List.getD]
  have ext : (log i).M.run pair=PMF.pure (history (z.2.take i.r)) := (field.run _ xw).trans (congrArg PMF.pure val)
  have lim3 := IDHostPacket.size_of_support (log i) pair (history (z.2.take i.r)) (by rw [ext];simp)
  have cnt := SigmaOrRawCount.law (log i).bound i.r (z.2.take i.r) lim3
  simp only [List.length_take,←Nat.min_assoc,Nat.min_self] at cnt
  rw [machine,Machine.run_andThenLin,sim,PMF.pure_bind,Machine.run_andThenLin,un,PMF.pure_bind,
    Machine.run_andThenLin,ext,PMF.pure_bind]
  exact cnt
end Foundations.SigmaAdaptiveProbe
