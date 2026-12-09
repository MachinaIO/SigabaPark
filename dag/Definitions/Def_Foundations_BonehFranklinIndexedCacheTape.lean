import Definitions.Def_Foundations_BLSVerifyMachine
import Definitions.Def_Foundations_BonehFranklinCacheIndex
import Definitions.Def_Foundations_BonehFranklinCipherClient
import Definitions.Def_Foundations_BLSSamplerLaw
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! A single private cache for public and scheme hash requests. On a miss,
the tape counts serialized entries to locate the reserved index, encodes the
fallback, and inserts it. Hits preserve both the previous marker and mask. -/
namespace Foundations.BonehFranklin.IndexedCacheTape
open SigabaNeo Cslib IndexedSimulator ShamirRoot Cascade.PacketRoute Yao.PrepWriter
open scoped ENNReal
def entry (P : CP) : Option (Fin P.val.q) → BLSCacheMachine.Entry
  | none => (true,[])
  | some r => (false,BLSBoundedSampler.word (P.val.q.log2+1) r.val)
def repr (P : CP) (s : Cache P) : GGM.VTable := s.map fun z => (z.1,entry P z.2)
def wire (P : CP) (s : Cache P) := Cascade.RedLookup.tableWord (repr P s)
def answer (P : CP) (r : Option (Fin P.val.q)) (s : Cache P) := BLSCacheMachine.output (repr P s) (entry P r)
def prepare (L : ℕ) := tuple [field L 2,field L 1,field L 2,field L 3]
def request (L : ℕ) :=
  let payload := test 1 0 (lit []) (field L 4)
  tuple [field L 2,field L 3,tuple [field L 2,field L 1,payload],field L 1,payload]
noncomputable def stage (E N idx B : ℕ) :=
  let L := 20*(B+1)
  seq (route L [1,2,3] (prepare L)) (seq (first L (BLSVerifyMachine.evaluator (CacheIndex.machine E idx L)))
    (seq (route L [1,2,3,4] (request L)) (BLSVerifyMachine.evaluator (BLSCacheMachine.machine E N (BLSCacheMachine.room E N)))))

def update (P : CP) (idx : ℕ) (q : Word) (s : Cache P) (v : Fin P.val.q) :=
  match s.lookup q with
  | some r => (r,s)
  | none =>
    let r := if s.length=idx then none else some v
    (r,(q,r)::s)

private theorem lookup (P : CP) (q : Word) (s : Cache P) :
    (repr P s).lookup q = (s.lookup q).map (entry P) := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨w,r⟩
    by_cases h : q=w
    · subst w;simp [repr]
    · simp only [repr,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr h,ite_false,Bool.false_eq_true] at ih ⊢
      exact ih

theorem run (P : CP) (E N idx B : ℕ) (q : Word) (s : Cache P) (v : Fin P.val.q)
    (hn : s.length≤N) (hold : ∀ e∈repr P s,GGMHM.EntOK E e)
    (fresh : ∀ r, GGMHM.EntOK E (q,entry P r))
    (room : q.length+(wire P s).length+(entry P (some v)).2.length≤B) :
    let r := update P idx q s v
    (stage E N idx B).M.run (encodeTuple [q,wire P s,(entry P (some v)).2])=PMF.pure (answer P r.1 r.2) := by
  let L := 20*(B+1)
  let tab := wire P s
  let val := (entry P (some v)).2
  let f := decide (s.length=idx)
  have span : q.length+tab.length+val.length≤B := room
  have dq : q.length≤L := by dsimp [L];omega
  have dt : tab.length≤L := by dsimp [L];omega
  have dv : val.length≤L := by dsimp [L];omega
  have init := route_run L [1,2,3] [q,tab,val] (prepare L)
    (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl (by simp [GGM.length_encodeTuple',L] at * <;> omega)
  have a : (route L [1,2,3] (prepare L)).M.run (encodeTuple [q,tab,val])=PMF.pure (encodeTuple [tab,q,tab,val]) := by
    simpa (config:={decide:=true}) [prepare,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
      Function.update_apply,List.take_of_length_le dq,List.take_of_length_le dt,List.take_of_length_le dv] using init
  have ind : (BLSVerifyMachine.evaluator (CacheIndex.machine E idx L)).M.run tab=PMF.pure [f] := by
    simpa only [BLSVerifyMachine.evaluator,tab,wire,repr,List.length_map,f] using CacheIndex.run_cache E idx L (repr P s) hold dt
  have keep := first_run L (BLSVerifyMachine.evaluator (CacheIndex.machine E idx L)) tab [q,tab,val]
    (by simp [GGM.length_encodeTuple',L] at * <;> omega)
  rw [ind,PMF.pure_map] at keep
  let e := if s.length=idx then entry P none else entry P (some v)
  have post := route_run L [1,2,3,4] [[f],q,tab,val] (request L)
    (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl (by simp [GGM.length_encodeTuple',L] at * <;> omega)
  have b : (route L [1,2,3,4] (request L)).M.run (encodeTuple [[f],q,tab,val]) =
      PMF.pure (BLSCacheMachine.input q (repr P s) e) := by
    rw [post]
    have marker (b : Bool) : [b].length≤L := by change 1≤20*(B+1);omega
    have td : (Cascade.RedLookup.tableWord (repr P s)).length≤L := dt
    have vd : (BLSBoundedSampler.word (P.val.q.log2+1) v.val).length≤L := dv
    by_cases yes : s.length=idx <;>
      simp (config:={decide:=true}) [request,value_tuple,field,slice,test,lit,env,port,GlueP.ld,GlueP.updApp,
        Function.update_apply,List.take_of_length_le dq,List.take_of_length_le dt,List.take_of_length_le dv,
        BLSCacheMachine.input,GGM.encE,e,f,yes,entry,tab,wire,val,List.take_of_length_le (marker _),List.take_of_length_le td,List.take_of_length_le vd]
  have valid : GGMHM.EntOK E (q,e) := by dsimp [e];split <;> apply fresh
  have last := BLSCacheMachine.law E N q (repr P s) e (by simpa [repr] using hn) hold valid
  rw [stage,followed _ _ _ _ a,followed _ _ _ _ keep,followed _ _ _ _ b]
  apply last.trans
  simp only [BLSCacheMachine.step,BLSCacheMachine.lookup_wire,lookup]
  cases h : s.lookup q with
  | some x => simp [BLSCacheMachine.step,BLSCacheMachine.lookup_wire,lookup,h,update,answer]
  | none => by_cases yes : s.length=idx <;>
      simp [BLSCacheMachine.step,BLSCacheMachine.lookup_wire,lookup,h,update,answer,e,yes,repr]

end Foundations.BonehFranklin.IndexedCacheTape
