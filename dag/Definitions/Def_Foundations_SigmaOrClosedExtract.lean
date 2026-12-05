import Definitions.Def_Foundations_SigmaOrClosedPublic

/-! Adapt the native branch extractor ABI to the OR fork. The output carries
the selected branch bit inside the extracted witness. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaOrClosedExtract
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigmaAndABI SigmaAndClosed SigmaProtocol
open ShamirRoot GQTape RSAHashWires RSAHashStages SigmaShares

def localSizes (a : Interface) := [a.header.length,a.statement,a.commit,a.response,a.response]
def pre (a : Interface) (y t z v : SigmaAndABI.W) := encodeTuple [a.header,y,t,z,v]
def tag (left : Bool) (v : SigmaAndABI.W) := one (left::v)
def order := tuple [.reg 0,.reg 1,.reg 2,.reg 5,.reg 3,.reg 6,.reg 4]
def tagged (left : Bool) := tuple [.cat (.literal [left]) (.reg 0)]
noncomputable def component (left : Bool) (a : Interface) (h : ℕ) :=
  seq (route (localSizes a++[h,h]) order) (seq (SigmaParallel.stage (a.impl.machine Alg.extract))
    (route [a.witness] (tagged left)))

theorem tagLaw (left : Bool) (a : Interface) (h : ℕ) (y t z v c d : SigmaAndABI.W)
    (hy : y.length=a.statement) (ht : t.length=a.commit) (hz : z.length=a.response) (hv : v.length=a.response)
    (hc : c.length=h) (hd : d.length=h) (μ : PMF SigmaAndABI.W)
    (hr : raw a Alg.extract [y,t,c,z,d,v]=μ.map one) (hw : ∀ x∈μ.support,x.length=a.witness) :
    (component left a h).M.run (SigmaOrFork.packet (pre a y t z v) c d)=μ.map (tag left) := by
  let ws := [a.header,y,t,z,v,c,d]
  have e : SigmaOrFork.packet (pre a y t z v) c d=encodeTuple ws := by
    simp [ws,pre,SigmaOrFork.packet,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have eq := route_run (localSizes a++[h,h]) order ws (by simp [ws,localSizes,hy,ht,hz,hv,hc,hd])
  have eq' : (route (localSizes a++[h,h]) order).M.run (encodeTuple ws)=PMF.pure (encodeTuple [a.header,y,t,c,z,d,v]) := by
    simpa [ws,order,eval] using eq
  rw [e,component,followed _ _ _ _ eq',ShamirRoot.seq,Machine.run_andThenLin]
  change (raw a Alg.extract [y,t,c,z,d,v]).bind _=_
  rw [hr,PMF.bind_map,←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro x hx
  simpa [tagged,tag,one,eval] using route_run [a.witness] (tagged left) [x] (by simp [hw x hx])

noncomputable def fork (A B : Interface) (h : ℕ) :=
  SigmaOrFork.fork (bytes (localSizes A)) (bytes (localSizes B)) h (component true A h).M (component false B h).M

theorem law (A B : Interface) (h : ℕ) (yl yr tl tr zl zr vl vr c d e f : SigmaAndABI.W)
    (y1 : yl.length=A.statement) (y2 : yr.length=B.statement) (t1 : tl.length=A.commit) (t2 : tr.length=B.commit)
    (z1 : zl.length=A.response) (z2 : zr.length=B.response) (v1 : vl.length=A.response) (v2 : vr.length=B.response)
    (hc : c.length=h) (hd : d.length=h) (he : e.length=h) (hf : f.length=h) (μ ν : PMF SigmaAndABI.W)
    (ml : raw A Alg.extract [yl,tl,d,zl,f,vl]=μ.map one)
    (mr : raw B Alg.extract [yr,tr,OTP.xorWord c d,zr,OTP.xorWord e f,vr]=ν.map one)
    (hl : ∀ x∈μ.support,x.length=A.witness) (hr : ∀ x∈ν.support,x.length=B.witness) :
    (fork A B h).M.run (encodeTuple [pre A yl tl zl vl,pre B yr tr zr vr,c,d,e,f])=
      if d=f then ν.map (tag false) else μ.map (tag true) := by
  have lp : (pre A yl tl zl vl).length=bytes (localSizes A) := by simp [pre,enc_len,localSizes,y1,t1,z1,v1]
  have rp : (pre B yr tr zr vr).length=bytes (localSizes B) := by simp [pre,enc_len,localSizes,y2,t2,z2,v2]
  rw [fork,SigmaOrFork.run_fork _ _ _ _ _ _ _ _ _ _ _ lp rp hc hd he hf,
    tagLaw _ _ _ _ _ _ _ _ _ y1 t1 z1 v1 hd hf μ ml hl,
    tagLaw _ _ _ _ _ _ _ _ _ y2 t2 z2 v2 (by simp [hc]) (by simp [he]) ν mr hr]

end Foundations.SigmaOrClosedExtract
