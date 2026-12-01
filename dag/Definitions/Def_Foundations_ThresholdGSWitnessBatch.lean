import Definitions.Def_Foundations_ThresholdGSReportExecution
import Definitions.Def_Foundations_OPRFOneMorePrefetchDriver
import Definitions.Def_Foundations_ROMStatefulDriver

/-! # Physical external proof calls for an ordered GS report vector
A runtime packet contains fixed-width encoded witness-statement queries and
their share frames. Each real proof-game reply is paired with its submitted
share and appended to the outgoing report vector. -/
namespace Foundations.ThresholdGSWitnessBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter

def initW (B : ℕ) := let f:=field B; tuple [lit [],f 2]
noncomputable def init (B : ℕ) := route B [1,2] (initW B)
theorem init_run (B : ℕ) (st raw : ROM.Word) (h : (encodeTuple [st,raw]).length≤B) :
    (init B).M.run (encodeTuple [st,raw])=PMF.pure (encodeTuple [[],raw]) := by
  rw [init,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,raw]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [initW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l raw (by simp))]

def openPrivateW (B : ℕ) := let f:=field B; f 1
noncomputable def openPrivate (B : ℕ) := route B [1,2] (openPrivateW B)
theorem openPrivate_run (B : ℕ) (st q : ROM.Word) (h : (encodeTuple [st,q]).length≤B) :
    (openPrivate B).M.run (encodeTuple [st,q])=PMF.pure (st) := by
  rw [openPrivate,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,q]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [openPrivateW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l q (by simp))]

def appendW (B : ℕ) := let f:=field B; tuple [lit [],tuple [f 3,f 4,cat (f 5) (framed (cat (f 2) (framed (f 1))))]]
noncomputable def append (B : ℕ) := route B [1,2,3,4,5] (appendW B)
theorem append_run (B : ℕ) (proof share qs zs acc : ROM.Word) (h : (encodeTuple [proof,share,qs,zs,acc]).length≤B) :
    (append B).M.run (encodeTuple [proof,share,qs,zs,acc])=PMF.pure (encodeTuple [[],encodeTuple [qs,zs,acc ++ MultiTapeTM.frame (share++MultiTapeTM.frame proof)]]) := by
  rw [append,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[proof,share,qs,zs,acc]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [appendW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l proof (by simp)),List.take_of_length_le (l share (by simp)),List.take_of_length_le (l qs (by simp)),List.take_of_length_le (l zs (by simp)),List.take_of_length_le (l acc (by simp))]

def journalW (B : ℕ) := let f:=field B; tuple [f 3,tuple [f 1,f 2,f 3]]
noncomputable def journal (B : ℕ) := route B [1,2,3] (journalW B)
theorem journal_run (B : ℕ) (qs zs acc : ROM.Word) (h : (encodeTuple [qs,zs,acc]).length≤B) :
    (journal B).M.run (encodeTuple [qs,zs,acc])=PMF.pure (encodeTuple [acc,encodeTuple [qs,zs,acc]]) := by
  rw [journal,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[qs,zs,acc]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [journalW,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l qs (by simp)),List.take_of_length_le (l zs (by simp)),List.take_of_length_le (l acc (by simp))]

def submitW (Q w B : ℕ) := let r:=2*w+1;let f:=field B
  tuple [slice 1 0 Q,tuple [slice 2 0 r,slice 1 Q B,slice 2 r B,f 3]]
noncomputable def submit (Q w B : ℕ) := route B [1,2,3] (submitW Q w B)

theorem submit_run (Q w B : ℕ) (q z qs zs acc : ROM.Word) (hq : q.length=Q) (hz : z.length=w)
    (fit : (encodeTuple [q++qs,MultiTapeTM.frame z++zs,acc]).length ≤ B) :
    (submit Q w B).M.run (encodeTuple [q++qs,MultiTapeTM.frame z++zs,acc]) =
      PMF.pure (encodeTuple [q,encodeTuple [MultiTapeTM.frame z,qs,zs,acc]]) := by
  rw [submit,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have len (x) (h : x∈[q++qs,MultiTapeTM.frame z++zs,acc]) := (field_len _ _ h).trans fit
  have h1 := len _ (List.Mem.head _)
  have h2 := len _ (List.Mem.tail _ (List.Mem.head _))
  have h3 := len acc (by simp)
  have ql : qs.length≤B := by simp at h1;omega
  have zl : zs.length≤B := by simp at h2;omega
  have r : 2*w+1=(MultiTapeTM.frame z).length := by simp [hz]
  simp (config:={decide:=true}) [submitW,value_tuple,field,slice,env,port,ld,updApp,r,←hq,
    List.take_of_length_le ql,List.take_of_length_le zl,List.take_of_length_le h3]

noncomputable def plan (Q w B : ℕ) : ROMStatefulDriver.Plan 3 1 :=
  ![ROMStatefulDriver.localM (chain (openPrivate B) journal).M,
    ROMStatefulDriver.exchange 0 (chain (openPrivate B) (submit Q w)).M (append B).M,
    ROMStatefulDriver.localM (init B).M]

noncomputable def source (K nin cap : ℕ) :=
  InSubmit.submit (OPRFOneMorePrefetchDriver.machine (QFetchU.machine [] cap (GGMHM.idM cap)) K) nin
noncomputable def machine (Q w B K nin replyLimit : ℕ) : Machine 1 :=
  let F := plan Q w B
  ROMStatefulDriver.machine F (source K nin (ROMStatefulDriver.headM F 0).cost) replyLimit []

open ROMStatefulDriver
theorem clock (Q w B K nin L : ℕ) :
    let F := plan Q w B
    let A := source K nin (headM F 0).cost
    (machine Q w B K nin L).cost ≤
      (InlineFwd.fwdFactor0 (ports F A.time L []) (ROMStatefulDriver.clock F A.time L []) (width F A.time L []) 0 *
        InlineFwd.wsFactor 0)*A.cost := by exact ROMStatefulDriver.cost ..

variable {σ : Type}
noncomputable abbrev port (Q w B L : ℕ) (O : Fin 1 × ROM.Word → StateT σ PMF ROM.Word) :=
  ROMStatefulDriver.host (plan Q w B) L O

private theorem pureRead (M : Machine) (x a s : ROM.Word) (h : M.run x=PMF.pure (encodeTuple [a,s])) :
    OPRFOneMorePairResult.effect M x=PMF.pure (a,s) := by
  simp only [OPRFOneMorePairResult.effect,h,PMF.pure_map,OPRFOneMorePairResult.reads]

private theorem exchangeStep {a e : ℕ} {τ : Type} (F : ROMStatefulDriver.Plan a e)
    (i : Fin a) (o : Fin e) (prep after : Machine) (port : F i=ROMStatefulDriver.exchange o prep after)
    (L : ℕ) (q st req keep : ROM.Word) (O : Fin e × ROM.Word → StateT τ PMF ROM.Word) (l : τ)
    (h : prep.run (encodeTuple [st,q])=PMF.pure (encodeTuple [req,keep]))
    (response newState : ROM.Word × τ → ROM.Word)
    (post : ∀ z∈(O (o,req) l).support,
      after.run (MultiTapeTM.frame (z.1.take L)++keep)=PMF.pure (encodeTuple [response z,newState z])) :
    ROMStatefulDriver.host F L O (i,q) (st,l)=(O (o,req) l).map (fun z => (response z,newState z,z.2)) := by
  simp only [ROMStatefulDriver.host,port,ROMStatefulDriver.exchange,pureRead _ _ _ _ h,PMF.pure_bind]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  rw [pureRead _ _ _ _ (post z hz),PMF.pure_map];rfl

theorem roundLaw (Q w B L : ℕ) (O : Fin 1 × ROM.Word → StateT σ PMF ROM.Word)
    (q z qs zs acc : ROM.Word) (s : σ) (hq : q.length=Q) (hz : z.length=w)
    (h : (encodeTuple [encodeTuple [q++qs,MultiTapeTM.frame z++zs,acc],[]]).length ≤ B)
    (room : ∀ y∈(O (0,q) s).support,y.1.length ≤ L ∧
      (encodeTuple [y.1,MultiTapeTM.frame z,qs,zs,acc]).length ≤ B) :
    port Q w B L O (1,[]) (encodeTuple [q++qs,MultiTapeTM.frame z++zs,acc],s) =
      (O (0,q) s).map fun y => ([],encodeTuple [qs,zs,acc++MultiTapeTM.frame (encodeTuple [z,y.1])],y.2) := by
  let st := encodeTuple [q++qs,MultiTapeTM.frame z++zs,acc]
  let keep := encodeTuple [MultiTapeTM.frame z,qs,zs,acc]
  have prep : (chain (openPrivate B) (submit Q w)).M.run (encodeTuple [st,[]])=PMF.pure (encodeTuple [q,keep]) :=
    pure_chain _ _ _ _ (openPrivate_run B st [] h) (fun fit => submit_run Q w _ q z qs zs acc hq hz fit)
  apply exchangeStep (plan Q w B) 1 0 _ _ rfl L [] st q keep O s prep
  intro y hy
  obtain ⟨bound,fit⟩ := room y hy
  rw [List.take_of_length_le bound]
  have e : MultiTapeTM.frame z++MultiTapeTM.frame y.1=encodeTuple [z,y.1] := by simp [encodeTuple_cons,encodeTuple_nil]
  simpa only [e,keep,encodeTuple_cons] using append_run B y.1 (MultiTapeTM.frame z) qs zs acc fit

end Foundations.ThresholdGSWitnessBatch
