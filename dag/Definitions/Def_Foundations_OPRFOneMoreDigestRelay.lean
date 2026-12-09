import Definitions.Def_Foundations_SigmaParallel
import Definitions.Def_Foundations_OPRFOneMoreCacheExecution
import Definitions.Def_Foundations_Cascade_PacketChain

/-! # A single native second-hash transaction
The lookup flag controls a physical packet writer. The writer appends the
candidate exactly on a miss, then carries the resulting journal across the
actual random digest-cache machine. -/
namespace Foundations.OPRFOneMoreDigestRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ShamirRoot
open ROM FSCacheTape Cascade.RedLookup OPRFOneMoreCacheTapes OPRFOneMoreTapeView OPRFOneMoreOutputTape
open OPRFOneMoreClient
variable {G : Type} [DecidableEq G]

def prepare (B : ℕ) := tuple [tuple [field B 1,field B 2],field B 1,field B 2,field B 3,field B 4,field B 5]
def choose (B : ℕ) := tuple [tuple [field B 2,field B 3],test 1 0 (field B 6)
  (cat (framed (tuple [field B 4,field B 5])) (field B 6))]

theorem prep (B : ℕ) (k t i g out : ROM.Word) (h : (encodeTuple [k,t,i,g,out]).length ≤ B) :
    (route B [1,2,3,4,5] (prepare B)).M.run (encodeTuple [k,t,i,g,out]) =
      PMF.pure (encodeTuple [encodeTuple [k,t],k,t,i,g,out]) := by
  rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have len (v) (hv : v∈[k,t,i,g,out]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [prepare,value_tuple,field,slice,env,Yao.PrepWriter.port,ld,updApp,Function.update_apply,
    List.take_of_length_le (len k (by simp)),List.take_of_length_le (len t (by simp)),List.take_of_length_le (len i (by simp)),
    List.take_of_length_le (len g (by simp)),List.take_of_length_le (len out (by simp))]

def updated (flag : Option (Bool × ROM.Word)) (i g out : ROM.Word) :=
  if flag.isSome then out else MultiTapeTM.frame (encodeTuple [i,g]) ++ out

theorem pick (B : ℕ) (f : Option (Bool × ROM.Word)) (k t i g out : ROM.Word)
    (h : (encodeTuple [resultWord f,k,t,i,g,out]).length≤B) :
    (route B [1,2,3,4,5,6] (choose B)).M.run (encodeTuple [resultWord f,k,t,i,g,out]) =
      PMF.pure (encodeTuple [encodeTuple [k,t],updated f i g out]) := by
  rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have len (v) (hv : v∈[resultWord f,k,t,i,g,out]) := (field_len _ _ hv).trans h
  have hk := len k (by simp);have ht := len t (by simp);have hi := len i (by simp)
  have hg := len g (by simp);have ho := len out (by simp)
  cases f <;> simp (config:={decide:=true}) [choose,value_tuple,field,slice,env,Yao.PrepWriter.port,ld,updApp,Function.update_apply,
    test,cat,framed,updated,resultWord,hd,encodeTuple_cons,MultiTapeTM.frame,List.take_of_length_le hk,List.take_of_length_le ht,
    List.take_of_length_le hi,List.take_of_length_le hg,List.take_of_length_le ho]

noncomputable def digestStage (m n ell B : ℕ) :=
  chain (route B [1,2,3,4,5,6] (choose B)) (fun c => first c (SigmaParallel.stage (FSCacheTape.machine m n ell)))

noncomputable def stage (B m n ell : ℕ) :=
  carry (route B [1,2,3,4,5] (prepare B)) (fun _ => SigmaParallel.stage (probe m n)) (digestStage m n ell)

theorem native (C : Codec G ROM.Word) (B m n ell : ℕ) (s : Cache ROM.Word G ROM.Word) (x : ROM.Word) (g : G)
    (hm : s.second.length≤m) (hl : ell≤n) (hx : (secondKey C.group x g).length≤n)
    (ht : (wire (secondTable C.group s)).length≤n)
    (input : (encodeTuple [secondKey C.group x g,wire (secondTable C.group s),unary (assign s (x,g)).1,
      C.group g,output C s]).length≤B) :
    (stage B m n ell).M.run (encodeTuple [secondKey C.group x g,wire (secondTable C.group s),
      unary (assign s (x,g)).1,C.group g,output C s]) =
      (secondLaw (uniformWord ell) s x g).map (fun r => encodeTuple [encodeTuple [r.1,wire (secondTable C.group r.2)],output C r.2]) := by
  letI : BEq (ROM.Word × G) := by
    letI : BEq ROM.Word := instBEqOfDecidableEq
    exact inferInstance
  let k := secondKey C.group x g
  let t := wire (secondTable C.group s)
  let i := unary (assign s (x,g)).1
  let f := ((secondTable C.group s).lookup k).map (false,·)
  unfold stage
  apply pure_carry _ _ _ _ _ (resultWord f) _ (prep B _ _ _ _ _ input)
  · intro _;exact probe_law m n _ _ (by simpa [secondTable] using hm) hx ht
  intro hc
  unfold digestStage
  apply pure_chain _ _ _ _ (pick _ f _ _ _ _ _ hc)
  intro hpost
  rw [first_run _ _ _ _ hpost]
  change ((FSCacheTape.machine m n ell).run _).map _=_
  rw [digest C.group m n ell s x g hm hl hx ht,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro r hr
  have lookup : f = (s.second.lookup (x,g)).map (false,·) := by
    unfold f k
    rw [second_lookup]
  rw [lookup]
  unfold secondLaw at hr
  cases e : s.second.lookup (x,g) with
  | none =>
    rw [e] at hr
    obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    rfl
  | some v =>
    rw [e] at hr
    rw [(PMF.mem_support_pure_iff ..).mp hr]
    rfl

end Foundations.OPRFOneMoreDigestRelay
