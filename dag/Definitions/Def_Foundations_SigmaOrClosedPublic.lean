import Definitions.Def_Foundations_SigmaAndClosedBranch
import Definitions.Def_Foundations_SigmaOrClosedCost

/-! Native OR verification with strict nested framing. The right verifier
receives the XOR of the global challenge and the disclosed left share. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Foundations.SigmaOrClosedPublic
open SigabaNeo SigabaNeo.Tape.Prog Cslib GQTape ShamirRoot RSAHashStages RSAHashWires SigmaShares
open SigmaAndABI SigmaAndClosedPacket SigmaAndClosed SigmaProtocol
abbrev W := List Bool
def sizes (A B : Interface) (p h : ℕ) := [p,limbs2 A.statement B.statement,limbs2 A.commit B.commit,h,
  2*h+2*A.response+2*B.response+3]
def locals (A : Interface) := [A.header.length,A.statement,A.commit,A.response]
def localReq (A : Interface) (y t z : W) := encodeTuple [A.header,y,t,z]
def abis (A : Interface) (h : ℕ) := locals A ++ [h]
noncomputable def component (A : Interface) (h : ℕ) := seq (route (abis A h) (tuple [.reg 0,.reg 1,.reg 2,.reg 4,.reg 3]))
  (SigmaParallel.stage (A.impl.machine Alg.verify))
theorem component_run (A : Interface) (h : ℕ) (y t z d : W) (hy : y.length=A.statement) (ht : t.length=A.commit)
    (hz : z.length=A.response) (hd : d.length=h) :
    (component A h).M.run (SigmaShares.request (localReq A y t z) d)=raw A Alg.verify [y,t,d,z] := by
  have pkt : SigmaShares.request (localReq A y t z) d=encodeTuple [A.header,y,t,z,d] := by simp [SigmaShares.request,localReq,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [pkt,component,followed _ _ _ _ (route_run _ _ _ (by simp [abis,locals,hy,ht,hz,hd]))]
  rfl
def parts (i h a b : ℕ) := (firstField i h,secondField i h a,
  Expr.payload b (.drop (2*a+1) (.drop (2*h+1) (.reg i))))
theorem parts_run (ws : List W) (i : ℕ) (d a b : W) (eq : ws[i]?.getD []=encodeTuple [d,a,b]) :
    let s := parts i d.length a.length b.length
    eval id (encodeTuple ws) ws s.1=d ∧ eval id (encodeTuple ws) ws s.2.1=a ∧ eval id (encodeTuple ws) ws s.2.2=b := by
  simp only [parts,firstField,secondField,eval,eq,encodeTuple_cons,←length_frame,List.drop_left,id_eq,payload_frame,and_self]
def inputs (A B : Interface) (h : ℕ) :=
  let z := parts 4 h A.response B.response
  tuple [tuple [.literal A.header,firstField 1 A.statement,firstField 2 A.commit,z.2.1],
    tuple [.literal B.header,secondField 1 A.statement B.statement,secondField 2 A.commit B.commit,z.2.2],.reg 3,z.1]
def word (pw yl yr tl tr c d zl zr : W) := encodeTuple [pw,pairWord yl yr,pairWord tl tr,c,encodeTuple [d,zl,zr]]

noncomputable def verifyCore (A B : Interface) (p h : ℕ) :=
  seq (route (sizes A B p h) (inputs A B h))
    (seq (orStage (bytes (locals A)) (bytes (locals B)) h 3 3 (component A h).M (component B h).M) verdict)
def schema (A B : Interface) (pw : W) (h : ℕ) := SigmaPacket.layout [pw.map some,pat (.paired A.statement B.statement),
  pat (.paired A.commit B.commit),wildPat h,SigmaPacket.layout [wildPat h,wildPat A.response,wildPat B.response]]
noncomputable def verifier (A B : Interface) (pw : W) (h : ℕ) :=
  SigmaClosedGuard.machine (schema A B pw h) (verifyCore A B pw.length h).M

theorem valid (A B : Interface) (pw yl yr tl tr c d zl zr : W) (h : ℕ)
    (y1 : yl.length=A.statement) (y2 : yr.length=B.statement) (t1 : tl.length=A.commit) (t2 : tr.length=B.commit)
    (hc : c.length=h) (hd : d.length=h) (z1 : zl.length=A.response) (z2 : zr.length=B.response) :
    LamportCanonU.FitsWord (schema A B pw h) (word pw yl yr tl tr c d zl zr) := by
  apply (layouts ..).mpr
  refine .cons ((SigmaPacket.literal ..).mpr rfl) (.cons ((cell ..).mpr ⟨.paired yl yr,congrArg₂ Field.paired y1 y2,rfl⟩)
    (.cons ((cell ..).mpr ⟨.paired tl tr,congrArg₂ Field.paired t1 t2,rfl⟩) (.cons ((LamportCanonU.wild ..).mpr hc)
      (.cons ((layouts ..).mpr (.cons ((LamportCanonU.wild ..).mpr hd) (.cons ((LamportCanonU.wild ..).mpr z1) (.cons ((LamportCanonU.wild ..).mpr z2) .nil)))) .nil))))

theorem run (A B : Interface) (pw yl yr tl tr c d zl zr : W) (h : ℕ)
    (y1 : yl.length=A.statement) (y2 : yr.length=B.statement) (t1 : tl.length=A.commit) (t2 : tr.length=B.commit)
    (hc : c.length=h) (hd : d.length=h) (z1 : zl.length=A.response) (z2 : zr.length=B.response) (a b : Bool)
    (ha : raw A Alg.verify [yl,tl,d,zl]=PMF.pure (result a))
    (hb : raw B Alg.verify [yr,tr,OTP.xorWord c d,zr]=PMF.pure (result b)) :
    (verifier A B pw h).run (word pw yl yr tl tr c d zl zr)=PMF.pure (result (a && b)) := by
  have pos : 0<(schema A B pw h).length := by simp only [schema,SigmaPacket.layout,List.length_append,LamportCanonU.frame_length];omega
  rw [verifier,SigmaClosedGuard.run _ _ pos, dite_eq_left (valid A B pw yl yr tl tr c d zl zr h y1 y2 t1 t2 hc hd z1 z2)]
  let ws := [pw,pairWord yl yr,pairWord tl tr,c,encodeTuple [d,zl,zr]]
  have sizesOk : ws.map List.length=sizes A B pw.length h := by
    simp [ws,pairWord,sizes,limbs2,encodeTuple_cons,encodeTuple_nil,y1,y2,t1,t2,hc,hd,z1,z2];omega
  have L := firstField_eval ws 1 yl yr rfl
  have R := secondField_eval ws 1 yl yr rfl
  have T := firstField_eval ws 2 tl tr rfl
  have U := secondField_eval ws 2 tl tr rfl
  have Z := parts_run ws 4 d zl zr rfl
  simp only [y1,y2,t1,t2,z1,z2,hd] at L R T U Z
  have eq := route_run _ (inputs A B h) ws sizesOk
  have eq' : (route (sizes A B pw.length h) (inputs A B h)).M.run (word pw yl yr tl tr c d zl zr)=
      PMF.pure (encodeTuple [localReq A yl tl zl,localReq B yr tr zr,c,d]) := by
    simpa only [inputs,eval_tuple,List.map_cons,List.map_nil,L,R,T,U,Z.1,Z.2.1,Z.2.2,eval,List.map_id_fun,id_eq,localReq,show ws[3]?.getD []=c from rfl,show word pw yl yr tl tr c d zl zr=encodeTuple ws from rfl] using eq
  rw [verifyCore,followed _ _ _ _ eq']
  apply or_verify
  · simp [locals,localReq,enc_len,y1,t1,z1]
  · simp [locals,localReq,enc_len,y2,t2,z2]
  · exact hc
  · exact hd
  · exact (component_run _ _ _ _ _ _ y1 t1 z1 hd).trans ha
  · exact (component_run _ _ _ _ _ _ y2 t2 z2 (by simp [hc])).trans hb

theorem reject (A B : Interface) (pw : W) (h : ℕ) (w : W) (bad : ¬ LamportCanonU.FitsWord (schema A B pw h) w) :
    (verifier A B pw h).run w=PMF.pure [] := by
  apply (SigmaClosedGuard.run _ _ (by simp only [schema,SigmaPacket.layout,List.length_append,LamportCanonU.frame_length];omega) w).trans
  simp [bad]
theorem component_det (A : Interface) (h : ℕ) : (component A h).M.Deterministic :=
  seq_det _ _ (route_det _ _) (A.impl.deterministic Alg.verify rfl)
theorem deterministic (A B : Interface) (pw : W) (h : ℕ) : (verifier A B pw h).Deterministic := by
  apply SigmaClosedGuard.deterministic
  apply seq_det _ _ (route_det _ _)
  apply seq_det _ _ _ verdict_det
  apply seq_det _ _ (save_det _ _ _ (seq_det _ _ (OTP.otpMachine_deterministic 0 h) (route_det _ _)))
  apply seq_det _ _ (route_det _ _)
  exact par_det _ _ _ _ _ _ (component_det A h) (component_det B h)
end Foundations.SigmaOrClosedPublic
