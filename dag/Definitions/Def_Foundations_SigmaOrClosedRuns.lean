import Definitions.Def_Foundations_SigmaOrClosedABI

/-! Execution laws for both choices of honest OR witness on the native ABI. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Foundations.SigmaOrClosedRuns
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigmaAndABI SigmaAndClosed SigmaShares SigmaProtocol
open ShamirRoot RSAHashStages RSAHashWires GQTape SigmaOrClosedProver

def localInput (honest : Bool) (A : Interface) (x y : Word) :=
  if honest then encodeTuple [A.header,x,y] else encodeTuple [A.header,y]

theorem first_run (side : Bool) (A B : Interface) (pw x yl yr : Word) (h : ℕ) (hx : x.length=(real side A B).witness)
    (hy : yl.length=A.statement) (hr : yr.length=B.statement) (μ ν : Word → PMF (Word × Word))
    (ml : ∀ d,d.length=h → (A.impl.machine (alg side)).run (SigmaOrHonest.localLeft side (localInput side A x yl) d)=(μ d).map SigmaORView.report)
    (mr : ∀ d,d.length=h → (B.impl.machine (alg (!side))).run (SigmaOrHonest.localRight side (localInput (!side) B x yr) d)=(ν d).map SigmaORView.report)
    (sl : ∀ d,d.length=h → ∀ z∈(μ d).support,z.1.length=A.commit ∧ z.2.length=stateLen side A)
    (sr : ∀ d,d.length=h → ∀ z∈(ν d).support,z.1.length=B.commit ∧ z.2.length=stateLen (!side) B) :
    (SigmaOrClosedProver.commit A B pw.length h).M.run (encodeTuple [pw,wit side x,pairWord yl yr]) =
      (uniformWord h).bind fun d => SigmaCompose.pair (μ d) (ν d) (SigmaOrHonest.packed d) := by
  let ws := [pw,wit side x,pairWord yl yr]
  have len : ws.map List.length=cSizes side A B pw.length := by simp [ws,wit,pairWord,cSizes,wt,limbs2,encodeTuple_cons,encodeTuple_nil,hx,hy,hr];omega
  have q := SigmaOrClosedChoice.run (2*pw.length+2) (bytes (cSizes true A B pw.length)) (bytes (cSizes false A B pw.length))
    (first true A B pw.length h).M (first false A B pw.length h).M (encodeTuple ws) side
    (by rw [enc_len,len];cases side <;> rfl) (SigmaOrClosedChoice.witnessBit pw x side [pairWord yl yr])
  have chosen : (SigmaOrClosedProver.commit A B pw.length h).M.run (encodeTuple ws)=(first side A B pw.length h).M.run (encodeTuple ws) := by
    cases side <;> exact q
  rw [chosen]
  have L := firstField_eval ws 2 yl yr rfl
  have R := secondField_eval ws 2 yl yr rfl
  rw [hy] at L
  rw [hy,hr] at R
  have xx : eval id (encodeTuple ws) ws SigmaOrClosedProver.x=x := by simp [SigmaOrClosedProver.x,ws,wit,eval]
  have arg := route_run _ (tuple [args1 side true A B,args1 (!side) false A B]) ws len
  have arg' : (route (cSizes side A B pw.length) (tuple [args1 side true A B,args1 (!side) false A B])).M.run (encodeTuple ws)=
      PMF.pure (encodeTuple [localInput side A x yl,localInput (!side) B x yr]) := by
    cases side <;> simpa only [args1,real,y,localInput,eval_tuple,List.map_cons,List.map_nil,xx,L,R,Bool.false_eq_true,
        Bool.not_true,Bool.not_false,ite_false,ite_true,eval,List.map_id_fun,id_eq] using arg
  rw [SigmaOrClosedProver.first,followed _ _ _ _ arg']
  apply SigmaOrHonest.run_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ ν ml mr sl sr
  · cases side <;> simp_all [localInput,localLen,real,enc_len]
  · cases side <;> simp_all [localInput,localLen,real,enc_len]

def rp (a : Interface) (x y st : Word) := encodeTuple [a.header,x,y,st]
def leftInput (side : Bool) (A : Interface) (x yl l : Word) := if side then rp A x yl l else l
def rightInput (side : Bool) (B : Interface) (x yr r : Word) := if side then r else rp B x yr r

theorem second_run (side : Bool) (A B : Interface) (pw x yl yr d l r c : Word) (h : ℕ)
    (hx : x.length=(real side A B).witness) (y1 : yl.length=A.statement) (y2 : yr.length=B.statement)
    (hd : d.length=h) (hc : c.length=h) (hl : l.length=stateLen side A) (hr : r.length=stateLen (!side) B)
    (μ : PMF Word)
    (call : raw (real side A B) Alg.respond [x,if side then yl else yr,if side then l else r,OTP.xorWord c d]=μ.map one)
    (width : ∀ w∈μ.support,w.length=(real side A B).response) :
    (SigmaOrClosedProver.respond A B pw.length h).M.run (encodeTuple [pw,wit side x,pairWord yl yr,encodeTuple [d,l,r],c]) =
      μ.map (fun z => one (if side then encodeTuple [OTP.xorWord c d,z,r] else encodeTuple [d,l,z])) := by
  let ws := [pw,wit side x,pairWord yl yr,encodeTuple [d,l,r],c]
  have len : ws.map List.length=rSizes side A B pw.length h := by
    simp [ws,rSizes,cSizes,pairWord,wt,wit,privateWidth,limbs2,encodeTuple_cons,encodeTuple_nil,hx,y1,y2,hd,hl,hr,hc];omega
  have q := SigmaOrClosedChoice.run (2*pw.length+2) (bytes (rSizes true A B pw.length h)) (bytes (rSizes false A B pw.length h))
    (second true A B pw.length h).M (second false A B pw.length h).M (encodeTuple ws) side
    (by rw [enc_len,len];cases side <;> rfl) (SigmaOrClosedChoice.witnessBit pw x side [pairWord yl yr,encodeTuple [d,l,r],c])
  have chosen : (SigmaOrClosedProver.respond A B pw.length h).M.run (encodeTuple ws)=(second side A B pw.length h).M.run (encodeTuple ws) := by
    cases side <;> exact q
  rw [chosen]
  have L := firstField_eval ws 2 yl yr rfl
  have R := secondField_eval ws 2 yl yr rfl
  have Z := SigmaOrClosedPublic.parts_run ws 3 d l r rfl
  rw [y1] at L;rw [y1,y2] at R;rw [hd,hl,hr] at Z
  have xx : eval id (encodeTuple ws) ws SigmaOrClosedProver.x=x := by simp [SigmaOrClosedProver.x,ws,wit,eval]
  let X := leftInput side A x yl l
  let Y := rightInput side B x yr r
  have e := route_run _ (rArgs side A B h) ws len
  have e' : (route (rSizes side A B pw.length h) (rArgs side A B h)).M.run (encodeTuple ws)=PMF.pure (encodeTuple [d,X,Y,c]) := by
    cases side <;> simpa only [X,Y,rArgs,responsePacket,real,y,rp,leftInput,rightInput,eval_tuple,List.map_cons,List.map_nil,
      xx,L,R,Z.1,Z.2.1,Z.2.2,Bool.false_eq_true,ite_false,ite_true,eval,List.map_id_fun,id_eq,show ws[4]?.getD []=c from rfl] using e
  have xl : X.length=rLen side A := by cases side <;> simp_all [X,leftInput,rp,rLen,stateLen,real,enc_len]
  have yl' : Y.length=rLen (!side) B := by cases side <;> simp_all [Y,rightInput,rp,rLen,stateLen,real,enc_len]
  have rawEq : ((real side A B).impl.machine Alg.respond).run
      (SigmaShares.request (if side then X else Y) (OTP.xorWord c d))=μ.map one := by
    cases side <;> simpa [X,Y,rp,leftInput,rightInput,real,raw,SigmaShares.request,encodeTuple_cons,encodeTuple_nil,List.append_assoc] using call
  have m := real_run _ _ μ rawEq width
  have step := SigmaOrResponse.run_response side h _ _ _ _ d X Y c hd xl yl' hc (m ▸ width)
  rw [m] at step
  rw [second,followed _ _ _ _ e',ShamirRoot.seq,Machine.run_andThenLin,step,PMF.bind_map,←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro z hz
  have k := width z hz
  let out := SigmaOrResponse.res side d (OTP.xorWord c d) X Y z
  have lenOut : out.length=frame3 h A.response B.response := by
    cases side <;> simp_all [out,SigmaOrResponse.res,X,Y,leftInput,rightInput,frame3,real,stateLen,encodeTuple_cons,encodeTuple_nil] <;> omega
  have carry := routing _ [] (tuple [.input]) out lenOut
  change (routeN _ [] _).M.run out=_
  cases side <;> simpa [out,X,Y,SigmaOrResponse.res,leftInput,rightInput,one,routeN,eval] using carry

theorem sim_run (A B : Interface) (pw yl yr c : Word) (h : ℕ) (hy : yl.length=A.statement) (hr : yr.length=B.statement)
    (hc : c.length=h) (μ ν : Word → PMF (Word × Word))
    (ml : ∀ d,d.length=h → raw A Alg.simulate [yl,d]=(μ d).map SigmaORView.report)
    (mr : ∀ d,d.length=h → raw B Alg.simulate [yr,d]=(ν d).map SigmaORView.report)
    (sl : ∀ d,d.length=h → ∀ z∈(μ d).support,z.1.length=A.commit ∧ z.2.length=A.response)
    (sr : ∀ d,d.length=h → ∀ z∈(ν d).support,z.1.length=B.commit ∧ z.2.length=B.response) :
    (simulator A B pw.length h).M.run (encodeTuple [pw,pairWord yl yr,c])=
      (uniformWord h).bind fun d => SigmaCompose.pair (μ d) (ν (OTP.xorWord c d)) (SigmaORView.assembled d) := by
  let ws := [pw,pairWord yl yr,c]
  have l := firstField_eval ws 1 yl yr rfl
  have r := secondField_eval ws 1 yl yr rfl
  rw [hy] at l;rw [hy,hr] at r
  have eq := route_run [pw.length,limbs2 A.statement B.statement,h] (simInput A B) ws
    (by simp [ws,pairWord,encodeTuple_cons,encodeTuple_nil,limbs2,hy,hr,hc];omega)
  have eq' : (route [pw.length,limbs2 A.statement B.statement,h] (simInput A B)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple [encodeTuple [A.header,yl],encodeTuple [B.header,yr],c]) := by
    simpa only [simInput,eval_tuple,List.map_cons,List.map_nil,l,r,eval,List.map_id_fun,id_eq,show ws[2]?.getD []=c from rfl] using eq
  rw [simulator,followed _ _ _ _ eq']
  apply SigmaORView.run_simulator _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc μ ν _ _ sl sr
  · simp [localLen,enc_len,hy]
  · simp [localLen,enc_len,hr]
  · intro d hd;simpa [raw,SigmaShares.request,encodeTuple_cons,encodeTuple_nil,List.append_assoc] using ml d hd
  · intro d hd;simpa [raw,SigmaShares.request,encodeTuple_cons,encodeTuple_nil,List.append_assoc] using mr d hd
end Foundations.SigmaOrClosedRuns
