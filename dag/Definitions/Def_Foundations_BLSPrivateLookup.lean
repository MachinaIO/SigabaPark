import Definitions.Def_Foundations_BLSEntryMachine
import Definitions.Def_Foundations_BLSCacheEncoding
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! # Closed BLS mark-and-mask lookup with a shared tape dictionary -/
namespace Foundations.BLSPrivateLookup
open SigabaNeo SigabaNeo.Lattices.Algo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing
open BLSGroupROM ShamirRoot Yao.PrepWriter Cascade.PacketRoute GGM GGMHM GlueP Cascade.RedLookup

def flatten (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3])
def format (B : ℕ) :=
  tuple [field B 3,field B 4,tuple [field B 3,field B 1,field B 2],field B 1,field B 2]

noncomputable def unpack (B : ℕ) := route B [1,2,3] (flatten B)
noncomputable def pack (B : ℕ) := route B [1,2,3,4] (format B)

theorem unpack_run (B : ℕ) (x y z : Word) (h : (encodeTuple [x,y,z]).length≤B) :
    (unpack B).M.run (encodeTuple [x,y,z]) = PMF.pure (x++encodeTuple [y,z]) := by
  rw [unpack,route_run _ _ _ _ (by unfold Reserved; decide) (by decide) (by decide) rfl h]
  have len (v : Word) (hv : v∈[x,y,z]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [flatten,cat,value_tuple,field,slice,env,port,ld,updApp,
    Function.update_apply,List.take_of_length_le (len x (by simp)),List.take_of_length_le (len y (by simp)),
    List.take_of_length_le (len z (by simp))]

theorem pack_run (B : ℕ) (b : Bool) (s q : Word) (st : VTable)
    (h : (encodeTuple [[b],s,q,tableWord st]).length≤B) :
    (pack B).M.run (encodeTuple [[b],s,q,tableWord st]) = PMF.pure (BLSCacheMachine.input q st (b,s)) := by
  rw [pack,route_run _ _ _ _ (by unfold Reserved; decide) (by decide) (by decide) rfl h]
  have len (v : Word) (hv : v∈[[b],s,q,tableWord st]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [format,value_tuple,field,slice,env,port,ld,updApp,GGM.encE,
    Function.update_apply,BLSCacheMachine.input,List.take_of_length_le (len [b] (by simp)),
    List.take_of_length_le (len s (by simp)),List.take_of_length_le (len q (by simp)),
    List.take_of_length_le (len (tableWord st) (by simp))]

def wire (P : Certified.Params) (e : Entry P) : BLSCacheMachine.Entry :=
  (e.1,toBits (BLSEntryMachine.widthOf P.val.q) e.2.val)

noncomputable def stage (P : Certified.Params) (Q t E N B : ℕ) : Stage :=
  seq (first B (BLSEntryMachine.sampler (Q+1) P.val.q t))
    (seq (unpack B) (seq (pack B)
      (BLSVerifyMachine.evaluator (BLSCacheMachine.machine E N (BLSCacheMachine.room E N)))))

theorem runs (P : Certified.Params) (Q t E N B : ℕ) (q : Word) (st : VTable)
    (start : (encodeTuple [[],q,tableWord st]).length≤B)
    (middle : ∀ v, (encodeTuple [BLSEntryMachine.encode P v,q,tableWord st]).length≤B)
    (endSize : ∀ v, (encodeTuple [[(wire P v).1],(wire P v).2,q,tableWord st]).length≤B) :
    (stage P Q t E N B).M.run (encodeTuple [[],q,tableWord st]) =
      (BLSBoundedReduction.entries P Q t).bind (fun v =>
        (BLSCacheMachine.machine E N (BLSCacheMachine.room E N)).run (BLSCacheMachine.input q st (wire P v))) := by
  rw [stage,ShamirRoot.seq,Machine.run_andThenLin,first_run _ _ _ _ start,BLSEntryMachine.law,
    PMF.bind_map,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro v _
  simp only [Function.comp_apply]
  rw [followed _ _ _ _ (unpack_run _ _ _ _ (middle v))]
  have join : BLSEntryMachine.encode P v ++ encodeTuple [q,tableWord st] =
      encodeTuple [[(wire P v).1],(wire P v).2,q,tableWord st] := by
    simp [BLSEntryMachine.encode,wire,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [join,followed _ _ _ _ (pack_run _ _ _ _ _ (endSize v))]
  rfl

end Foundations.BLSPrivateLookup
