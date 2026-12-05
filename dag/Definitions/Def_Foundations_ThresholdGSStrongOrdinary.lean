import Definitions.Def_Foundations_ThresholdGSStrongPhysical

/-! # Physical dispatch to the ordinary strong-CCA word ABI
A positive strong decryption is tagged with a leading true bit. The reducer
recovers the ciphertext base from the saved request. Every rejection returns
an empty report and restores the private state without parsing the request. -/
namespace Foundations.ThresholdGSStrongOrdinary
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter

def requestW (B : ℕ) := let f:=field B; tuple [f 2,tuple [f 2,f 1]]
noncomputable def request (B : ℕ) := route B [1,2] (requestW B)
theorem request_run (B : ℕ) (st req : ROM.Word) (h : (encodeTuple [st,req]).length≤B) :
    (request B).M.run (encodeTuple [st,req])=PMF.pure (encodeTuple [req,encodeTuple [req,st]]) := by
  rw [request,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,req]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [requestW,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l req (by simp))]

def branchArgsW (B : ℕ) := let f:=field B; tuple [tuple [lit [],f 3],tuple [f 2,slice 1 1 B,f 3],test 1 0 (lit [true]) (lit [])]
noncomputable def branchArgs (B : ℕ) := route B [1,2,3] (branchArgsW B)
theorem branchArgs_run (B : ℕ) (answer req st : ROM.Word) (h : (encodeTuple [answer,req,st]).length≤B) :
    (branchArgs B).M.run (encodeTuple [answer,req,st])=PMF.pure (encodeTuple [encodeTuple [[],st],encodeTuple [req,(answer.drop 1).take B,st],if hd answer then [true] else []]) := by
  rw [branchArgs,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[answer,req,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [branchArgsW,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l answer (by simp)),List.take_of_length_le (l req (by simp)),List.take_of_length_le (l st (by simp))]

def openCTW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 2,f 3])
noncomputable def openCT (B : ℕ) := route B [1,2,3] (openCTW B)
theorem openCT_run (B : ℕ) (ct y st : ROM.Word) (h : (encodeTuple [ct,y,st]).length≤B) :
    (openCT B).M.run (encodeTuple [ct,y,st])=PMF.pure (ct ++ encodeTuple [y,st]) := by
  rw [openCT,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[ct,y,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [openCTW,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l ct (by simp)),List.take_of_length_le (l y (by simp)),List.take_of_length_le (l st (by simp))]

def strongReplyW (B : ℕ) := let f:=field B; tuple [tuple [lit [true],f 1,f 6],f 7]
noncomputable def strongReply (B : ℕ) := route B [1,2,3,4,5,6,7] (strongReplyW B)
theorem strongReply_run (B : ℕ) (base body tag proof ad y st : ROM.Word) (h : (encodeTuple [base,body,tag,proof,ad,y,st]).length≤B) :
    (strongReply B).M.run (encodeTuple [base,body,tag,proof,ad,y,st])=PMF.pure (encodeTuple [encodeTuple [[true],base,y],st]) := by
  rw [strongReply,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[base,body,tag,proof,ad,y,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [strongReplyW,test,lit,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l base (by simp)),List.take_of_length_le (l body (by simp)),List.take_of_length_le (l tag (by simp)),List.take_of_length_le (l proof (by simp)),List.take_of_length_le (l ad (by simp)),List.take_of_length_le (l y (by simp)),List.take_of_length_le (l st (by simp))]

noncomputable def accept (c : ℕ) (handler : ℕ → ShamirRoot.Stage) :=
  chain (openCT c) (fun d => chain (strongReply d) handler)
noncomputable def answer (c : ℕ) (handler : ℕ → ShamirRoot.Stage) :=
  chain (branchArgs c) (fun d => Cascade.PacketBranch.stage d (SigmaParallel.stage (GGMHM.idM d)) (accept d handler))

theorem reject (c : ℕ) (handler : ℕ → ShamirRoot.Stage) (req st : ROM.Word)
    (h : (encodeTuple [[],req,st]).length ≤ c) :
    (answer c handler).M.run (encodeTuple [[],req,st])=PMF.pure (encodeTuple [[],st]) := by
  apply pure_chain _ _ _ _ (branchArgs_run _ _ _ _ h)
  intro fit
  rw [Cascade.PacketBranch.run_stage _ _ _ _ _ _ fit]
  exact GGMHM.run_idM _ _ ((field_len _ _ (List.Mem.head _)).trans fit)

theorem success (c : ℕ) (handler : ℕ → ShamirRoot.Stage) (v e u p ad z st : ROM.Word) (d : PMF ROM.Word)
    (h : (encodeTuple [true::z,encodeTuple [v,e,u,p,ad],st]).length ≤ c)
    (next : ∀ k,(encodeTuple [encodeTuple [[true],v,z],st]).length ≤ k →
      (handler k).M.run (encodeTuple [encodeTuple [[true],v,z],st])=d) :
    (answer c handler).M.run (encodeTuple [true::z,encodeTuple [v,e,u,p,ad],st])=d := by
  have hz : z.length≤c := by have := (field_len _ _ (List.Mem.head _)).trans h; simp at this;omega
  apply pure_chain _ _ _ _ (branchArgs_run _ _ _ _ h)
  intro fit
  rw [Cascade.PacketBranch.run_stage _ _ _ _ _ _ fit]
  simp only [hd,List.head?_cons,Option.getD_some,ite_true,List.cons_ne_nil,ite_false,List.drop_succ_cons,
    List.drop_zero,List.take_of_length_le hz] at fit ⊢
  apply pure_chain _ _ _ _ (openCT_run _ _ _ _ ((field_len _ _ (List.Mem.tail _ (List.Mem.head _))).trans fit))
  intro cap
  have eq : encodeTuple [v,e,u,p,ad] ++ encodeTuple [z,st]=encodeTuple [v,e,u,p,ad,z,st] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq] at cap ⊢
  apply pure_chain _ _ _ _ (strongReply_run _ _ _ _ _ _ _ _ cap)
  exact next _

open ROMStatefulDriver
open Cslib.Crypto.Protocols.SecretSharing
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

noncomputable def plan (w b B : ℕ) (hash : ℕ → ShamirRoot.Stage) (prove : Machine) : Plan 4 3 :=
  let pre := (ThresholdGSProgrammablePorts.forward B).M
  let pass := GGMHM.idM B
  let limit := ThresholdGSReportCapacity.cap ((OPRFOneMorePairResult.machine prove).cost+w+3*B+1) N
  let decrypt := fun c => ThresholdGSStrongPhysical.decryption prove w limit N c
    (ThresholdGSProgrammableReconstruct.machine (P:=P) p L num w b)
  ![localM (ThresholdGSProgrammablePorts.simulate B hash).M,exchange 0 pre pass,exchange 1 pre pass,
    exchange 2 (request B).M (answer B decrypt).M]

noncomputable def code (Q : Plan 4 3) (I : Machine) (B : ℕ) : Plan 6 3 :=
  Fin.append Q ![localM (ThresholdGSProgrammablePorts.fetch B).M,localM (ThresholdGSProgrammablePorts.setup B I).M]
noncomputable def client (F : Plan 6 3) (A : Machine 4) (nin : ℕ) :=
  InSubmit.submit (QFetchU.machine [] (headM F 4).cost A) nin
noncomputable def reducer (F : Plan 6 3) (A : Machine 4) (nin out : ℕ) := machine F (client F A nin) out []

private theorem viewWidth {σ : Type} (F : Plan 6 3) (O : Fin 3 × ROM.Word → StateT σ PMF ROM.Word)
    (out : ℕ) (st : ROM.Word × σ) (r : ROM.Word × ROM.Word × σ) (localPort : (F 4).channel=none)
    (hr : r∈(host F out O (4,[]) st).support) : r.1.length ≤ (headM F 4).cost := by
  simp only [host,localPort,PMF.mem_support_map_iff] at hr
  obtain ⟨v,hv,rfl⟩ := hr
  exact (sizes _ _ v hv).1

private theorem startClient {σ : Type} (F : Plan 6 3) (A : Machine 4) (nin : ℕ)
    (O : Fin 6 × ROM.Word → StateT σ PMF ROM.Word) (x : ROM.Word) (hx : x.length=nin) (s : σ)
    (bound : ∀ a∈(O (5,x) s).support,∀ r∈(O (4,[]) a.2).support,r.1.length≤(headM F 4).cost) :
    (client F A nin).runWith O x s=(O (5,x) s).bind (fun a => (O (4,[]) a.2).bind fun r =>
      A.runWith (fun q => O (q.1.castSucc.castSucc,q.2)) r.1 r.2) := by
  rw [client,InSubmit.runWith_submit _ _ O x hx]
  apply Probability.PMF.bind_congr_on_support
  exact fun a ha => QFetchU.machine_law [] _ (fun q => O (q.1.castSucc,q.2)) A a.2 (bound a ha)

theorem execution {σ : Type} (Q : Plan 4 3) (I : Machine) (B : ℕ) (A : Machine 4) (nin out : ℕ)
    (O : Fin 3 × ROM.Word → StateT σ PMF ROM.Word) (x : ROM.Word) (hx : x.length=nin) (s : σ) :
    let F := code Q I B
    let J := host F out O
    (reducer F A nin out).runWith O x s =
      ((J (5,x) ([],s)).bind fun a => (J (4,[]) a.2).bind fun r =>
        A.runWith (fun q => J (q.1.castSucc.castSucc,q.2)) r.1 r.2).map (fun r => (r.1,r.2.2)) := by
  intro F J
  have tag : (F 4).channel=none := by
    change ((Fin.append Q ![localM (ThresholdGSProgrammablePorts.fetch B).M,localM (ThresholdGSProgrammablePorts.setup B I).M])
      (Fin.natAdd 4 (0 : Fin 2))).channel=none
    simp only [Fin.append,Fin.addCases_right,Matrix.cons_val_zero,localM]
  have eq := startClient F A nin J x hx ([],s) (fun a _ r hr => viewWidth F O out a.2 r tag hr)
  exact (ROMStatefulDriver.run F _ out [] x O s).trans (congrArg (PMF.map (fun r => (r.1,r.2.2))) eq)

theorem clock (F : Plan 6 3) (A : Machine 4) (nin out : ℕ) :
    let D := client F A nin
    (reducer F A nin out).cost ≤ (InlineFwd.fwdFactor0 (ports F D.time out []) (ROMStatefulDriver.clock F D.time out [])
      (width F D.time out []) 0 * InlineFwd.wsFactor 0)*D.cost := by exact ROMStatefulDriver.cost ..

noncomputable def native (group : DLog.ZpParams) (hv : group.Valid) [Fact group.q.Prime] [NeZero group.p]
    (params : Shamir.Params (ZMod group.q) (Fin N)) (corrupt : Finset (Fin N)) (enumerate : Fin m ≃ corrupt)
    (b t B n tableCap : ℕ) (g : (ZMod group.p)ˣ) (sp : SigmaProtocol.Params) (A : Machine 4) (nin out : ℕ) : Machine 3 :=
  let Q := plan (P:=group.p) params corrupt enumerate group.width b B
    (fun c => ThresholdGSBoundedHash.stage ⟨FiatShamirROMChaumPedersen.capacity group,sp.chalLen⟩ c tableCap n)
    (ThresholdGSFlatProofPort.stage group hv sp t B n).M
  let I := ThresholdGSProgrammableSetup.machine params corrupt enumerate group.width b t g
  reducer (code Q I B) A nin out

end Foundations.ThresholdGSStrongOrdinary
