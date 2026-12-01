import Definitions.Def_Foundations_GeneralLamportRedExtract
import Definitions.Def_Foundations_HORSTForgeryDriver

/-! # Recovering the planted HORST preimage from a raw forgery
The forged message is run through its actual selection encoder. The parser
walks the compact opening list by the rank of the planted bit and strips the
authentication path from the selected pair. -/
namespace Foundations.HORSTPlantedExtract
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GlueP GGMHM
open GeneralLamport.Native GeneralLamport.Native.RedExtract ShamirRoot MerkleTree
open RSAHashWires RSAHashStages
abbrev W := List Bool
noncomputable def pick (w L j : ℕ) : Machine :=
  parseM [1,2] (prog w j) (L+1) L

theorem stage_run {N : ℕ} (w L : ℕ) (j : Fin N) (S : Finset (Fin N)) (hj : j∈S)
    (ss : List W) (hw : ∀ x∈ss,x.length=w) (hl : ss.length=(ordered S).length)
    (cap : (encodeTuple [mask S,encodeTuple ss]).length≤L) :
    (pick w L j.val).run (encodeTuple [mask S,encodeTuple ss]) =
      PMF.pure (extractWord S j (encodeTuple ss)) := by
  let s : Store 42 := ld [1,2] [mask S,encodeTuple ss]
  let k := (ordered S).idxOf j
  have hi : k < ss.length := by rw [hl];exact List.idxOf_lt_length_iff.mpr (by simp [ordered,hj])
  have hn : j.val < (mask S).length := by simpa [mask] using j.isLt
  have hh : (mask S)[j.val]=true := by simp [mask,hj]
  have hs : ss.length=((mask S).filter id).length := by
    simpa [mask,ordered,List.ofFn_eq_map,num] using hl
  rw [pick,run_parseM _ (by unfold Reserved;decide) _ (RedExtract.flags ..).1 (RedExtract.flags ..).2 _ _ _ rfl
    (fun z hz => Nat.lt_succ_of_le ((Cascade.PacketRoute.field_len _ _ hz).trans cap)) cap]
  change PMF.pure (run (prog w j.val) s 41)=_
  rw [prog,run_seq,advance_run _ _ _ _ _ (show s 1=mask S by simp [s,ld,updApp])
    (show s 2=encodeTuple ss by simp [s,ld,updApp]) hw hs,ranked _ _ hj,take,run_ifBit]
  simp only [Function.update_self,List.drop_eq_getElem_cons hn,hh,hd_cons,ite_true]
  let store := Function.update (Function.update s 2 (encodeTuple (ss.drop k))) 1 (true::(mask S).drop (j.val+1))
  have rd := run_rdN (o:=41) (x:=2) (d:=39) (by decide) (by decide) (by decide)
    ss[k] (encodeTuple (ss.drop (k+1))) (w+1) store (by
      change encodeTuple (ss.drop k)=_
      rw [List.drop_eq_getElem_cons hi,encodeTuple_cons])
    (by simp [store,s,ld,updApp]) (by rw [hw _ (List.getElem_mem ..)];omega)
  change PMF.pure (run (rdN 41 2 39 (w+1)) store 41)=_
  rw [rd];simp [store,s,ld,updApp,extractWord,Glue.decL_encodeTuple,List.getElem?_eq_getElem (show (ordered S).idxOf j < ss.length from hi),k]

noncomputable def extractor (q : Params) (L j : ℕ) (E : Machine) :=
  (Carry.onFirst E L).andThenLin ((pick (HORSTManyPaths.openingLen q) L j).andThenLin
    (route [q.itemLen,HORSTManyPaths.proofLen q] (.reg 0)).M)

theorem preimage (q : Params) (L : ℕ) (j : Fin (HORSTManyPaths.n q)) (E : Machine)
    (m : W) (S : Finset (Fin (HORSTManyPaths.n q))) (hj : j∈S) (ss : List W)
    (hw : ∀ x∈ss,x.length=HORSTManyPaths.openingLen q) (hl : ss.length=(ordered S).length)
    (enc : E.run m=PMF.pure (mask S))
    (before : (encodeTuple [m,encodeTuple ss]).length≤L)
    (after : (encodeTuple [mask S,encodeTuple ss]).length≤L)
    (x path : W) (hx : x.length=q.itemLen) (hp : path.length=HORSTManyPaths.proofLen q)
    (atSlot : ss[(ordered S).idxOf j]?=some (encodeTuple [x,path])) :
    (extractor q L j.val E).run (encodeTuple [m,encodeTuple ss])=PMF.pure x := by
  have keep := Carry.run_onFirst E L m (encodeTuple [encodeTuple ss]) before
  have selected : extractWord S j (encodeTuple ss)=encodeTuple [x,path] := by
    simp [extractWord,Glue.decL_encodeTuple,atSlot,List.getD]
  rw [extractor,Machine.run_andThenLin,encodeTuple_cons,keep,enc,PMF.pure_map,PMF.pure_bind]
  change ((pick _ L j.val).andThenLin _).run (encodeTuple [mask S,encodeTuple ss])=_
  rw [Machine.run_andThenLin,stage_run _ _ _ _ hj _ hw hl after,selected,PMF.pure_bind]
  rw [RSAHashStages.route_run _ _ _ (by simp [hx,hp])]
  simp [eval,List.getD]
end Foundations.HORSTPlantedExtract
