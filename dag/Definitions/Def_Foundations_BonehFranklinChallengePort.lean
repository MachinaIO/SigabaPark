import Definitions.Def_Foundations_BonehFranklinNativeLookup
import Definitions.Def_Foundations_BonehBoyenChallengeCipher
import Definitions.Def_Foundations_Cascade_PacketChain

/-! Complete cryptographic transaction for an admitted stopped-IBE challenge.
The reserved index is decided from the same sampled cache as extraction and
public hashing. On a hit of the reserved entry the stage emits the actual
KDF/cipher output. An ordinary entry returns an abort and preserves the cache. -/
namespace Foundations.BonehFranklin.ChallengePort
open SigabaNeo SigabaNeo.Tape.Prog Cslib IndexedSimulator ShamirRoot Cascade.PacketRoute Cascade.PacketChain
open Yao.PrepWriter IndexedCacheTape
open scoped ENNReal
def prepare (B : ℕ) := tuple [tuple [field B 1,field B 2],field B 3,field B 4,field B 5]
def openCache (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4])
def request (B : ℕ) := tuple [tuple [field B 4,field B 5,field B 6],field B 1,field B 3]
def select (B : ℕ) := tuple [test 2 0 (field B 1) (lit []),field B 2,field B 3]
noncomputable def cipher (C : Components) (N : ℕ) := BonehBoyen.ChallengeCipher.stage N
  (KDF.paramsWord C.kdfParams) (Cipher.paramsWord C.cipherParams) (C.kdf.machine .eval) (C.cipher.machine .enc) false
noncomputable def render (C : Components) (N : ℕ) :=
  chain (route N [1,2,3,4] (openCache N)) fun B =>
    carry (route B [1,2,3,4,5,6] (request B)) (cipher C) fun L => route L [1,2,3] (select L)
noncomputable def stage (P : CP) (C : Components) (E N idx B t : ℕ) :=
  carry (route (20*(B+1)) [1,2,3,4,5] (prepare (20*(B+1)))) (fun _ => SampledCache.stage P E N idx B t) (render C)
noncomputable def out (P : CP) (C : Components) (d : Ticket) (m : Word) (r : Option (Fin P.val.q)) (s : Cache P) : PMF Word :=
  match r with
  | none => (body d C m).map fun y => encodeTuple [y,[true],wire P s]
  | some _ => PMF.pure (encodeTuple [[],[false],wire P s])

private theorem constant {α β : Type} (D : PMF α) (y : β) : D.map (fun _ => y)=PMF.pure y := PMF.map_const ..
attribute [local irreducible] first route ShamirRoot.seq SampledCache.stage BonehBoyen.ChallengeCipher.stage
theorem render_run (P : CP) (C : Components) (N : ℕ) (d : Ticket) (m : Word) (r : Option (Fin P.val.q)) (s : Cache P)
    (len : (encodeTuple [answer P r s,d.header,d.target,m]).length≤N) :
    (render C N).M.run (encodeTuple [answer P r s,d.header,d.target,m])=out P C d m r s := by
  let z := entry P r
  let table := wire P s
  let ws := [answer P r s,d.header,d.target,m]
  let xs := [[z.1],z.2,table,d.header,d.target,m]
  have f (v : Word) (hv : v∈ws) := List.take_of_length_le ((field_len _ _ hv).trans len)
  have openLaw := route_run N [1,2,3,4] ws (openCache N) (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl len
  have one : (route N [1,2,3,4] (openCache N)).M.run (encodeTuple ws)=PMF.pure (encodeTuple xs) := by
    rw [openLaw]
    simp (config:={decide:=true}) [ws,openCache,cat,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
      f _ (by simp [ws] : answer P r s∈ws),f d.header (by simp [ws]),f d.target (by simp [ws]),f m (by simp [ws])]
    simp [xs,answer,BLSCacheMachine.output,table,z,wire,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  apply pure_chain _ _ _ _ one
  intro hx
  generalize (route N [1,2,3,4] (openCache N)).bound=B at hx ⊢
  have g (v : Word) (hv : v∈xs) := List.take_of_length_le ((field_len _ _ hv).trans hx)
  have two := route_run B [1,2,3,4,5,6] xs (request B) (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hx
  let arg := encodeTuple [d.header,d.target,m]
  have req : (route B [1,2,3,4,5,6] (request B)).M.run (encodeTuple xs)=PMF.pure (encodeTuple [arg,[z.1],table]) := by
    rw [two]
    simp (config:={decide:=true}) [xs,arg,request,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
      g _ (by simp [xs] : [z.1]∈xs),g table (by simp [xs]),g d.header (by simp [xs]),g d.target (by simp [xs]),g m (by simp [xs])]
  let post := fun y : Word => PMF.pure (encodeTuple [if z.1 then y else [],[z.1],table])
  have pipeline := carry_run _ (cipher C) (fun L => route L [1,2,3] (select L)) _ arg [[z.1],table] req (body d C m) id (by
    intro k
    have inner := (field_len _ arg (by simp : arg∈[arg,[z.1],table])).trans k
    have v (w : Word) (hw : w∈[d.header,d.target,m]) := (field_len _ _ hw).trans inner
    rw [PMF.map_id]
    have bytes : BonehBoyen.ChallengeCipher.packet false d.header = fun ct => encodeTuple [d.header,ct] := by
      funext ct;simp [BonehBoyen.ChallengeCipher.packet,BonehBoyen.ChallengeCipher.headerBytes,encodeTuple_cons,encodeTuple_nil]
    simpa [arg,cipher,body,bytes,BonehBoyen.ChallengeCipher.packet,BonehBoyen.ChallengeCipher.headerBytes,encodeTuple_cons,encodeTuple_nil] using
      BonehBoyen.ChallengeCipher.run _ C.kdfParams C.cipherParams C.kdf C.cipher false d.header d.target m (v _ (by simp)) (v _ (by simp)) (v _ (by simp))) post
  apply Eq.trans (pipeline ?_)
  · cases r <;> simp [post,out,z,entry,PMF.map,Function.comp_def,table]
  intro y _ h
  generalize (first _ _).bound=L at h ⊢
  have f₁ := List.take_of_length_le ((field_len _ y (by simp : y∈[y,[z.1],table])).trans h)
  have f₂ := List.take_of_length_le ((field_len _ [z.1] (by simp : [z.1]∈[y,[z.1],table])).trans h)
  have f₃ := List.take_of_length_le ((field_len _ table (by simp : table∈[y,[z.1],table])).trans h)
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  cases flag : z.1 <;> rw [flag] at f₂ <;> simp (config:={decide:=true}) [post,select,test,value_tuple,lit,field,slice,env,port,
    GlueP.ld,GlueP.updApp,flag,f₁,f₂,f₃]

attribute [local irreducible] render
theorem run (P : CP) (C : Components) (E N idx B t : ℕ) (d : Ticket) (q m : Word) (s : Cache P)
    (hn : s.length≤N) (old : ∀ e∈repr P s,GGMHM.EntOK E e) (fresh : ∀ r,GGMHM.EntOK E (q,entry P r))
    (cap : q.length+(wire P s).length+(2*(P.val.q.log2+1)+1)≤B)
    (hdr : d.header.length≤B) (target : d.target.length≤B) (msg : m.length≤B) :
    (stage P C E N idx B t).M.run (encodeTuple [q,wire P s,d.header,d.target,m])=
      (BLSBoundedSampler.boundedFin P.val.q t).bind fun v =>
        let z := update P idx q s v
        out P C d m z.1 z.2 := by
  let xs := [q,wire P s,d.header,d.target,m]
  let L := 20*(B+1)
  have sz : (encodeTuple xs).length≤L := by simp [xs,L,GGM.length_encodeTuple'];omega
  have f (v : Word) (hv : v∈xs) := List.take_of_length_le ((field_len _ _ hv).trans sz)
  have one := route_run L [1,2,3,4,5] xs (prepare L) (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl sz
  have pre : (route L [1,2,3,4,5] (prepare L)).M.run (encodeTuple xs)=PMF.pure (encodeTuple [encodeTuple [q,wire P s],d.header,d.target,m]) := by
    rw [one]
    simp (config:={decide:=true}) [xs,prepare,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
      f q (by simp [xs]),f _ (by simp [xs] : wire P s∈xs),f d.header (by simp [xs]),f d.target (by simp [xs]),f m (by simp [xs])]
  apply carry_run _ _ _ _ _ [d.header,d.target,m] pre _ _ (fun _ => SampledCache.run P E N idx B t q s hn old fresh cap)
  intro v _ h
  exact render_run P C _ d m _ _ h
end Foundations.BonehFranklin.ChallengePort
