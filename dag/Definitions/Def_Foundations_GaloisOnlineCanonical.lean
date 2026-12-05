import Definitions.Def_Foundations_GaloisOnlinePorts
import Definitions.Def_Foundations_GaloisOnlineSecurity
import Definitions.Def_Foundations_GaloisUsedVerification

/-! Both native ports agree with variable-IV GCM under the actual block challenger's length guard. -/
set_option maxRecDepth 8192
namespace Foundations.GaloisOnlineCanonical
open SigabaNeo Cslib Turing GaloisBlockQueries GaloisAdaptiveDomains GaloisConcreteField GaloisHashedIV
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
open GaloisOnlineRound (word input)
open SealedTagWideSecurity (guarded)
open GaloisSerializedDigest (bytes)
theorem setup (g : Bits → Bits) : (SealedTagWideSecurity.guarded g GaloisReservedFetch.zero).take 128=PRF.funWord (g (fun _ => false)) := by
  simpa only [SealedTagWideSecurity.guarded,word,show GaloisReservedFetch.zero.length=128 from by simp [GaloisReservedFetch.zero],if_true] using GaloisOnlineRound.setup g
theorem batch (a : Params) (key : Bits) (v : NonceBytes) (p : Packet) (hv : v.val.length≤a.B) :
    GaloisRoundExchange.batch a (PRF.funWord key) (input v p)=(GaloisRuntimeStream.addresses a.L key v).flatten := by
  have h := GaloisRoundExchange.addresses a (PRF.funWord key) (input v p)
  rw [show GaloisRoundPacket.field (input v p)=bytes v.val from (GaloisRoundPacket.fields ..).1] at h
  simpa using (congrArg PMF.support ((GaloisRuntimeStream.prepared a.B a.L key v hv).symm.trans h)).symm
theorem onBlocks (j : ℕ) (xs : List W) (h : xs.length≤j+1) (wid : ∀ x∈xs,x.length=128) (g : Bits → Bits) :
    GaloisOnlineCipher.blocks j (SealedTagWideSecurity.guarded g) xs.flatten=GaloisOnlineCipher.blocks j (word g) xs.flatten := by
  rw [GaloisOnlineCipher.blocks,ParallelInnerRuntime.packets 128 128 (j+1) (by decide) _ xs h wid,
    GaloisOnlineCipher.blocks,ParallelInnerRuntime.packets 128 128 (j+1) (by decide) _ xs h wid]
  apply List.flatMap_congr
  intro x hx
  simp [SealedTagWideSecurity.guarded,word,wid x hx]
theorem encryption (a : Params) (u : ℕ) (hw : a.t+u=128) (v : NonceBytes) (p : Packet) (g : Bits → Bits)
    (hv : v.val.length≤a.B) (ha : p.val.ad.length≤a.B) (hc : p.val.ct.length≤a.B) (fits : (p.val.ct.length+15)/16≤a.L) :
    GaloisOnlinePorts.oracle a (SealedTagWideSecurity.guarded g) ((SealedTagWideSecurity.guarded g GaloisReservedFetch.zero).take 128) (0,input v p) ()=
      PMF.pure (GaloisRoundReply.encode (eval g (GaloisVariableRound.operation a.t u hw v p)),()) := by
  rw [setup]
  let key := g (fun _ => false)
  have e := onBlocks a.L (GaloisRuntimeStream.addresses a.L key v) (by simp [GaloisRuntimeStream.addresses])
    (by simp [GaloisRuntimeStream.addresses,PRF.funWord_length]) g
  rw [←batch a key v p hv] at e
  change (GaloisRoundExchange.result a (PRF.funWord key) (input v p) (GaloisOnlineCipher.blocks a.L (SealedTagWideSecurity.guarded g) (GaloisRoundExchange.batch a (PRF.funWord key) (input v p)))).map (fun w => (w,()))=_
  rw [e]
  simpa only [GaloisOnlineRound.setup,GaloisOnlineCipher.oracle,GaloisOnlineCipher.reply,key] using GaloisOnlineRound.operation a u hw v p g hv ha hc fits
theorem tag (a : Params) (u : ℕ) (hw : a.t+u=128) (v : NonceBytes) (p : Packet) (c : BitString a.t) (g : Bits → Bits)
    (hv : v.val.length≤a.B) (ha : p.val.ad.length≤a.B) (hc : p.val.ct.length≤a.B) :
    GaloisOnlinePorts.oracle a (SealedTagWideSecurity.guarded g) ((SealedTagWideSecurity.guarded g GaloisReservedFetch.zero).take 128) (1,encodeTuple [bytes v.val,bytes p.val.ad,bytes p.val.ct,PRF.funWord c]) ()=
      PMF.pure ([decide (PRF.funWord (GaloisUsedVerification.actualTag a.t u hw g v p.val)=PRF.funWord c)],()) := by
  rw [setup]
  let key := g (fun _ => false)
  let q := encodeTuple [bytes v.val,bytes p.val.ad,bytes p.val.ct,PRF.funWord c]
  let b := GaloisVerifyExchange.auth a
  let x := initial (bits.symm key) v
  have eq : GaloisRoundExchange.batch b (PRF.funWord key) q=PRF.funWord x := by
    have h := GaloisRoundExchange.addresses b (PRF.funWord key) q
    rw [show GaloisRoundPacket.field q=bytes v.val from (GaloisVerifyPacket.fields ..).1] at h
    have eq : (GaloisRuntimeStream.addresses b.L key v).flatten=GaloisRoundExchange.batch b (PRF.funWord key) q := by
      simpa using congrArg PMF.support ((GaloisRuntimeStream.prepared b.B b.L key v hv).symm.trans h)
    rw [←eq]
    simp [b,GaloisVerifyExchange.auth,GaloisRuntimeStream.addresses,List.range_succ,GaloisVariableCounter.start,x]
  have mask : GaloisOnlineCipher.blocks a.L (SealedTagWideSecurity.guarded g) (PRF.funWord x)=PRF.funWord (g x) := by
    have h := ParallelInnerRuntime.packets 128 128 (a.L+1) (by decide) (SealedTagWideSecurity.guarded g) [PRF.funWord x]
      (by simp) (by simp [PRF.funWord_length])
    simpa [GaloisOnlineCipher.blocks,SealedTagWideSecurity.guarded,PRF.funWord_length,PRF.wordFun_funWord,List.take_of_length_le] using h
  have fs := GaloisVerifyPacket.fields (bytes v.val) (bytes p.val.ad) (bytes p.val.ct) (PRF.funWord c)
  simp only [GaloisOnlinePorts.oracle,show (1:Fin 2)≠0 from by decide,ite_false,GaloisOnlinePorts.tag,GaloisVerifyExchange.result,GaloisVerifyExchange.F]
  change (((GaloisTagDispatch.machine a.B a.t).run (encodeTuple [PRF.funWord key,GaloisRoundPacket.ad q,
    GaloisRoundPacket.msg q,(GaloisOnlineCipher.blocks a.L (SealedTagWideSecurity.guarded g) (GaloisRoundExchange.batch b (PRF.funWord key) q)).take 128])).map (fun tag => [decide (tag=GaloisVerifyPacket.claim q)])).map (fun w => (w,())) = _
  rw [eq,mask,List.take_of_length_le (PRF.funWord_length _).le,show GaloisRoundPacket.ad q=_ from fs.2.1,
    show GaloisRoundPacket.msg q=_ from fs.2.2.1,show GaloisVerifyPacket.claim q=_ from fs.2.2.2,GaloisTagDispatch.compiled a.B a.t u hw key (g x) p.val ha hc,PMF.pure_map,PMF.pure_map]
  rfl
end Foundations.GaloisOnlineCanonical
