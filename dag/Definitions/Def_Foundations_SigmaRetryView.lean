import Definitions.Def_Foundations_SigmaIndexedNativeWitness
namespace Foundations.SigmaRetryView
open SigabaNeo Cslib IDNamedFork IDHostCircuit ShamirRoot SigmaBookBitmap
open SigmaReplayTapeLayout (full)
open SigmaOrRawFields (domain)
abbrev Wd := List Bool
noncomputable def fields : Wire domain :=
  let u := root domain
  (u.atField 0).pair ((u.atField 1).atField 2)
noncomputable def source (A : Machine 1) (x : Wd) (g B h : ℕ) :=
  let L := logMachine A x g B h
  let U := LamportPostU.unpack L.cost
  L.andThenLin (U.andThenLin (fields.gate U.cost).M)
theorem run (A : Machine 1) (x b : Wd) (g B h : ℕ) (v : Fin B → C h) (bg : b.length=g) :
    let z := evaluate A x b v
    (source A x g B h).run (encodeTuple [b,full v])=PMF.pure (encodeTuple [z.1,encodeTuple (z.2.take B)]) := by
  intro z
  let L := logMachine A x g B h
  let U := LamportPostU.unpack L.cost
  let state := IDBankRouting.enc (IDPairLoader.outer b x,(List.ofFn v).drop z.2.length,z.2.take B)
  have law : L.run (encodeTuple [b,full v])=PMF.pure (Inline.pairOut z.1 state) := recorded A x b bg v
  have lim := (ElGamalM.length_le_time_of_mem L (encodeTuple [b,full v]) (Inline.pairOut z.1 state) (by rw [law];simp)).trans L.time_le_cost
  have unpack : U.run (Inline.pairOut z.1 state)=PMF.pure (encodeTuple [z.1,state]) := LamportPostU.unpack_run L.cost _ _ lim
  have fit := (ElGamalM.length_le_time_of_mem U (Inline.pairOut z.1 state) (encodeTuple [z.1,state]) (by rw [unpack];simp)).trans U.time_le_cost
  let d : domain.D U.cost := ⟨_,fit⟩
  have field : (fields.gate U.cost).M.run (encodeTuple [z.1,state])=PMF.pure (encodeTuple [z.1,encodeTuple (z.2.take B)]) := by
    apply (fields.run U.cost d).trans
    apply congrArg PMF.pure
    change encodeTuple [_,_]=_
    simp [value_at,root,domain,d,state,IDBankRouting.enc,IDChallengeBankTape.history,nth_tuple,List.getD]
  change (L.andThenLin (U.andThenLin (fields.gate U.cost).M)).run _=_
  rw [Machine.run_andThenLin,law,PMF.pure_bind,Machine.run_andThenLin,unpack,PMF.pure_bind,field]
noncomputable def snapshot (A : Machine 1) (x : Wd) (g B h : ℕ) :=
  RSAHashStages.save [g,B*h] .input (SigmaParallel.stage (source A x g B h))
noncomputable def keep (A : Machine 1) (x : Wd) (g B h N : ℕ) :=
  first N (snapshot A x g B h)
theorem packet (A : Machine 1) (x b row : Wd) (g B h N : ℕ) (v : Fin B → C h) (bg : b.length=g)
    (fit : (encodeTuple [encodeTuple [b,full v],row]).length≤N) :
    let z := evaluate A x b v
    (keep A x g B h N).M.run (encodeTuple [encodeTuple [b,full v],row])=
      PMF.pure (encodeTuple [encodeTuple [encodeTuple [z.1,encodeTuple (z.2.take B)],b,full v],row]) := by
  apply carried N (snapshot A x g B h) _ _ [row] fit
  apply RSAHashStages.save_run [g,B*h] .input (SigmaParallel.stage (source A x g B h)) [b,full v]
  · simp [bg,SigmaReplayTapeLayout.width]
  · exact run A x b g B h v bg
end Foundations.SigmaRetryView
