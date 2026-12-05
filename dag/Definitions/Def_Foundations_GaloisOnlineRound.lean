import Definitions.Def_Foundations_GaloisOnlineCipher

/-! The complete adaptive word port implements the variable-IV GCM encryption game on its canonical wire. -/
namespace Foundations.GaloisOnlineRound
open SigabaNeo Cslib Turing
open GaloisRoundExchange (Params)
open GaloisRuntimeStream (W)
open GaloisBlockQueries GaloisHashedIV GaloisAdaptiveDomains GaloisSerializedDigest GaloisConcreteField
def word (g : Bits → Bits) (a : W) := PRF.funWord (g (PRF.wordFun 128 a))
def input (v : NonceBytes) (p : Packet) := encodeTuple [bytes v.val,bytes p.val.ad,bytes p.val.ct]
theorem order (L : ℕ) (g : Bits → Bits) (key : Bits) (v : NonceBytes) :
    (GaloisRuntimeStream.addresses L key v).flatMap (fun a => (word g a).take 128)=GaloisRoundReply.typedBatch g key v L := by
  let x := initial (bits.symm key) v
  let f := fun j => PRF.funWord (g (GaloisVariableCounter.offset x (j+1)))
  have h : (List.range L).map f=List.ofFn (fun i : Fin L => f i.val) := by
    apply List.ext_getElem <;> simp
  simp only [GaloisRuntimeStream.addresses,List.range_succ_eq_map,List.map_cons,List.flatMap_cons,
    word,PRF.wordFun_funWord,List.take_of_length_le (PRF.funWord_length _).le,GaloisVariableCounter.start,
    List.map_map,List.flatMap_map,Function.comp_def]
  change _++(List.range L).flatMap f=_++(List.ofFn (fun i : Fin L => f i.val)).flatten
  rw [List.flatMap_def,h]
theorem canonical (a : Params) (u : ℕ) (hw : a.t+u=128) (v : NonceBytes) (p : Packet) (key : Bits) (g : Bits → Bits)
    (hv : v.val.length≤a.B) (ha : p.val.ad.length≤a.B) (hc : p.val.ct.length≤a.B) (fits : (p.val.ct.length+15)/16≤a.L) :
    GaloisOnlineCipher.oracle a (word g) (PRF.funWord key) (0,input v p) ()=
      PMF.pure (GaloisRoundReply.encode (GaloisVariableRound.answer a.t u hw (bits.symm key) (initial (bits.symm key) v) p (bits.symm ∘ g)),()) := by
  let q := input v p
  have fs := GaloisRoundPacket.fields (bytes v.val) (bytes p.val.ad) (bytes p.val.ct)
  change GaloisRoundPacket.field q=_ ∧ GaloisRoundPacket.ad q=_ ∧ GaloisRoundPacket.msg q=_ at fs
  have pureAddr := GaloisRoundExchange.addresses a (PRF.funWord key) q
  rw [fs.1] at pureAddr
  have hn := (GaloisRuntimeStream.prepared a.B a.L key v hv).symm.trans pureAddr
  have eq : GaloisRoundExchange.batch a (PRF.funWord key) q=(GaloisRuntimeStream.addresses a.L key v).flatten := by
    simpa using (congrArg PMF.support hn).symm
  have stream : GaloisOnlineCipher.blocks a.L (word g) (GaloisRoundExchange.batch a (PRF.funWord key) q)=
      GaloisRoundReply.typedBatch g key v a.L := by
    rw [eq,GaloisOnlineCipher.blocks,ParallelInnerRuntime.packets _ _ _ (by decide) _ _ (by simp [GaloisRuntimeStream.addresses])
      (by simp [GaloisRuntimeStream.addresses,PRF.funWord_length]),order]
  have len : (GaloisRoundReply.typedBatch g key v a.L).length≤a.R := by
    rw [←stream];exact ParallelRuntimeVector.size ..
  change (a.F.run (encodeTuple [PRF.funWord key,(GaloisOnlineCipher.blocks a.L (word g) (GaloisRoundExchange.batch a (PRF.funWord key) q)).take a.R,GaloisRoundPacket.ad q,GaloisRoundPacket.msg q])).map _=_
  rw [stream,List.take_of_length_le len,fs.2.1,fs.2.2,Params.F,GaloisRoundReply.bytes_law a.B a.L a.t u hw key v p g ha hc fits,PMF.pure_map]
theorem setup (g : Bits → Bits) : (word g GaloisReservedFetch.zero).take 128=PRF.funWord (g (fun _ => false)) := by
  have e : GaloisReservedFetch.zero=PRF.funWord (fun _ : Fin 128 => false) := by simp [GaloisReservedFetch.zero,PRF.funWord]
  simp [e,word,PRF.wordFun_funWord,List.take_of_length_le (PRF.funWord_length _).le]
theorem operation (a : Params) (u : ℕ) (hw : a.t+u=128) (v : NonceBytes) (p : Packet) (g : Bits → Bits)
    (hv : v.val.length≤a.B) (ha : p.val.ad.length≤a.B) (hc : p.val.ct.length≤a.B) (fits : (p.val.ct.length+15)/16≤a.L) :
    GaloisOnlineCipher.oracle a (word g) ((word g GaloisReservedFetch.zero).take 128) (0,input v p) ()=
      PMF.pure (GaloisRoundReply.encode (eval g (GaloisVariableRound.operation a.t u hw v p)),()) := by
  rw [setup,(GaloisVariableRound.round a.t u hw v p g).2]
  exact canonical a u hw v p _ g hv ha hc fits
end Foundations.GaloisOnlineRound
