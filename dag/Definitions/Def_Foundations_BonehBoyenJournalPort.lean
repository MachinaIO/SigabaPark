import Definitions.Def_Foundations_BonehBoyenSGNativePRF
import Definitions.Def_Foundations_BLSQuotaPorts

/-! Native fixed-width signature oracle with a runtime signing key, unary
quota and append-only encoded journal. The same packet routine executes a
deterministic or randomized signing slot. -/
namespace Foundations.BonehBoyen.JournalPort
open SigabaNeo SigabaNeo.Tape.Prog Cslib AdaptiveForgery ShamirRoot
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain
def logWord (j : Journal) := encodeTuple (j.map fun v => encodeTuple [v.1,v.2])
def store (pk sk tok log : Word) := encodeTuple [pk,sk,tok,log]
def encoded (pk sk : Word) (Q : ℕ) (j : Journal) := store pk sk (List.replicate (Q-j.length) true) (logWord j)
def gate (B : ℕ) := tuple [field B 1,tuple [lit [],tuple [field B 2,field B 3,field B 4,field B 5]],
  tuple [field B 1,field B 2,field B 3,field B 4,field B 5]]
def request (pw : Word) (B : ℕ) := tuple [tuple [lit pw,field B 3,field B 1],field B 1,field B 2,field B 3,field B 4,field B 5]
def splice (B : ℕ) := cat (field B 1) (tuple [field B 2,field B 3,field B 4,field B 5,field B 6])
def save (B : ℕ) := tuple [blank 5 (lit []) (field B 1),tuple [field B 3,field B 4,slice 5 1 B,
  blank 5 (field B 6) (cat (field B 6) (framed (tuple [field B 2,field B 1])))]]
noncomputable def sign (pw : Word) (S : Stage) (B : ℕ) :=
  carry (route B [1,2,3,4,5] (request pw B)) (fun _ => S) fun n =>
    chain (route n [1,2,3,4,5,6] (splice n)) fun k => route k [1,2,3,4,5,6] (save k)
noncomputable def port (p : Signature.Params) (l B : ℕ) (S : Stage) :=
  chain (BLSQuotaPorts.openState B) fun n => chain (route n [1,2,3,4,5] (gate n)) fun k =>
    BLSAdmission.stage (BLSRecognition.fixed l) k (sign (Signature.paramsWord p) S k)

attribute [local irreducible] first route ShamirRoot.seq BLSQuotaPorts.openState BLSAdmission.stage

private theorem rows (j : Journal) (m y : Word) :
    logWord (j++[(m,y)])=logWord j++Turing.MultiTapeTM.frame (encodeTuple [m,y]) := by
  simp [logWord,GGMHM.encodeTuple_append',encodeTuple_single]

private theorem request_run (pw : Word) (B : ℕ) (q pk sk tok log : Word)
    (h : (encodeTuple [q,pk,sk,tok,log]).length≤B) :
    (route B [1,2,3,4,5] (request pw B)).M.run (encodeTuple [q,pk,sk,tok,log])=
      PMF.pure (encodeTuple [encodeTuple [pw,sk,q],q,pk,sk,tok,log]) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have fit (v : Word) (hv : v∈[q,pk,sk,tok,log]) := List.take_of_length_le ((field_len _ _ hv).trans h)
  simp (config:={decide:=true}) [request,value_tuple,field,slice,lit,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,
    fit q (by simp),fit sk (by simp),fit pk (by simp),fit tok (by simp),fit log (by simp)]

private theorem splice_run (n : ℕ) (q pk sk tok log y : Word)
    (hb : (encodeTuple [encodeTuple [y],q,pk,sk,tok,log]).length≤n) :
    (route n [1,2,3,4,5,6] (splice n)).M.run (encodeTuple [encodeTuple [y],q,pk,sk,tok,log])=PMF.pure (encodeTuple [y,q,pk,sk,tok,log]) := by
  have sl := route_run n [1,2,3,4,5,6] [encodeTuple [y],q,pk,sk,tok,log] (splice n)
    (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hb
  have f (v : Word) (hv : v∈[encodeTuple [y],q,pk,sk,tok,log]) := List.take_of_length_le ((field_len _ _ hv).trans hb)
  have framedFit : (Turing.MultiTapeTM.frame y).take n=Turing.MultiTapeTM.frame y := by simpa [encodeTuple_single] using f (encodeTuple [y]) (by simp)
  rw [sl];simp (config:={decide:=true}) [splice,cat,value_tuple,field,slice,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,
      f _ (by simp : encodeTuple [y]∈_),f q (by simp),f pk (by simp),f sk (by simp),f tok (by simp),f log (by simp),encodeTuple_cons,encodeTuple_nil,framedFit]

private theorem save_run (k Q : ℕ) (q pk sk y : Word) (j : Journal)
    (hm : (encodeTuple [y,q,pk,sk,List.replicate (Q-j.length) true,logWord j]).length≤k) :
    (route k [1,2,3,4,5,6] (save k)).M.run (encodeTuple [y,q,pk,sk,List.replicate (Q-j.length) true,logWord j])=
    PMF.pure (if j.length<Q then encodeTuple [y,encoded pk sk Q (j++[(q,y)])] else encodeTuple [[],encoded pk sk Q j]) := by
  let tok := List.replicate (Q-j.length) true
  let log := logWord j
  change (encodeTuple [y,q,pk,sk,tok,log]).length≤k at hm
  change (route k [1,2,3,4,5,6] (save k)).M.run (encodeTuple [y,q,pk,sk,tok,log])=_
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hm]
  have ff (v : Word) (hv : v∈[y,q,pk,sk,tok,log]) := List.take_of_length_le ((field_len _ _ hv).trans hm)
  have dt : tok.tail.length≤k := by have := (field_len _ tok (by simp : tok∈[y,q,pk,sk,tok,log])).trans hm;simp;omega
  by_cases cap : j.length<Q
  · have non : tok≠[] := by simp [tok];omega
    have drop : tok.tail=List.replicate (Q-(j++[(q,y)]).length) true := by
      simp only [tok,List.tail_replicate,List.length_append,List.length_cons,List.length_nil,Nat.zero_add];exact congrArg (fun n => List.replicate n true) (by omega)
    have left : Q-(j.length+1)≤k := by rw [drop] at dt;simpa using dt
    simp (config:={decide:=true}) [save,value_tuple,cat,framed,field,slice,lit,blank,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,
      ff y (by simp),ff q (by simp),ff pk (by simp),ff sk (by simp),ff log (by simp),non,cap,encoded,store,
      List.take_of_length_le dt,drop,rows,log,Nat.min_eq_right left]
  · have no : tok=[] := by simp [tok,Nat.sub_eq_zero_of_le (by omega : Q≤j.length)]
    simp (config:={decide:=true}) [save,value_tuple,cat,framed,field,slice,lit,blank,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,
      ff pk (by simp),ff sk (by simp),ff log (by simp),no,cap,encoded,store,Nat.sub_eq_zero_of_le (by omega : Q≤j.length),log]

private theorem sign_run (p : Signature.Params) (S : Stage) (B Q : ℕ) (q pk sk : Word) (j : Journal)
    (D : PMF Word) (actual : S.M.run (encodeTuple [Signature.paramsWord p,sk,q])=D.map (fun y => encodeTuple [y]))
    (h : (encodeTuple [q,pk,sk,List.replicate (Q-j.length) true,logWord j]).length≤B) :
    (sign (Signature.paramsWord p) S B).M.run (encodeTuple [q,pk,sk,List.replicate (Q-j.length) true,logWord j])=
    if j.length<Q then D.map (fun y => encodeTuple [y,encoded pk sk Q (j++[(q,y)])]) else PMF.pure (encodeTuple [[],encoded pk sk Q j]) := by
  let tok := List.replicate (Q-j.length) true
  let log := logWord j
  let post := fun y => PMF.pure (if j.length<Q then encodeTuple [y,encoded pk sk Q (j++[(q,y)])] else encodeTuple [[],encoded pk sk Q j])
  have assembled := carry_run (route B [1,2,3,4,5] (request (Signature.paramsWord p) B)) (fun _ => S)
    (fun n => chain (route n [1,2,3,4,5,6] (splice n)) fun k => route k [1,2,3,4,5,6] (save k))
    _ _ [q,pk,sk,tok,log] (request_run _ B q pk sk tok log h) D (fun y => encodeTuple [y]) (fun _ => actual) post
  apply Eq.trans (assembled ?_)
  · by_cases ok : j.length<Q <;> simp [post,ok,PMF.map,Function.comp_def]
  intro y _ hb
  apply pure_chain _ _ _ _ (splice_run _ q pk sk tok log y hb)
  exact save_run _ Q q pk sk y j

theorem run (p : Signature.Params) (l B Q : ℕ) (S : Stage) (pk sk q : Word) (j : Journal)
    (width : ∀ m, Signature.IsMsg p m ↔ m.length=l)
    (D : Word → PMF Word) (actual : ∀ m, Signature.IsMsg p m →
      S.M.run (encodeTuple [Signature.paramsWord p,sk,m])=(D m).map fun y => encodeTuple [y])
    (h : (encodeTuple [q,encoded pk sk Q j]).length≤B) :
    (port p l B S).M.run (encodeTuple [q,encoded pk sk Q j])=
      (oracle p Q D (0,q) j).map (fun z => encodeTuple [z.1,encoded pk sk Q z.2]) := by
  let tok := List.replicate (Q-j.length) true
  let log := logWord j
  let ws := [q,pk,sk,tok,log]
  have flat := BLSQuotaPorts.openState_run B q (encoded pk sk Q j) h
  have one : encodeTuple [q]++encoded pk sk Q j=encodeTuple ws := by simp [ws,encoded,store,encodeTuple_cons,encodeTuple_nil,tok,log]
  rw [one] at flat
  apply pure_chain _ _ _ _ flat
  intro hn
  generalize (BLSQuotaPorts.openState B).bound=n at hn ⊢
  have fit (v : Word) (hv : v∈ws) := List.take_of_length_le ((field_len _ _ hv).trans hn)
  have two := route_run n [1,2,3,4,5] ws (gate n) (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hn
  have gateLaw : (route n [1,2,3,4,5] (gate n)).M.run (encodeTuple ws)=
      PMF.pure (encodeTuple [q,encodeTuple [[],encoded pk sk Q j],encodeTuple ws]) := by
    rw [two]
    simp (config:={decide:=true}) [ws,gate,value_tuple,field,slice,lit,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,
      fit q (by simp [ws]),fit pk (by simp [ws]),fit sk (by simp [ws]),fit tok (by simp [ws]),fit log (by simp [ws]),encoded,store,tok,log]
  apply pure_chain _ _ _ _ gateLaw
  intro hk
  rw [BLSAdmission.law _ _ _ _ _ _ hk]
  by_cases valid : Signature.IsMsg p q
  · rw [if_pos ((BLSRecognition.fixed_image l q).2 ((width q).1 valid))]
    have byte := (field_len _ (encodeTuple ws) (by simp : encodeTuple ws∈[q,encodeTuple [[],encoded pk sk Q j],encodeTuple ws])).trans hk
    rw [sign_run p S _ Q q pk sk j (D q) (actual q valid) byte]
    by_cases cap : j.length<Q <;> simp [oracle,valid,cap,PMF.map_comp,Function.comp_def]
  · rw [if_neg (fun h => valid ((width q).2 ((BLSRecognition.fixed_image l q).1 h)))]
    simp [oracle,valid]
end Foundations.BonehBoyen.JournalPort
