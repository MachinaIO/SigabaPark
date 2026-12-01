import Definitions.Def_Foundations_GaloisRoundPacket
import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! Seal the runtime plaintext under the returned primitive stream and keep the subkey private. -/
namespace Foundations.GaloisRoundReply
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP CSM TDFExchange
open GaloisRuntimeStream (W)
open GaloisConcreteField GaloisBlockQueries GaloisLengths GaloisHashedIV GaloisSerializedDigest GaloisAdaptiveDomains
def packet (N : ℕ) : Move (cap N) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 7 4).seq <|
  (Move.write 8 4 (by decide)).seq <|
  (Move.write 8 3 (by decide)).seq <|
  (Move.write 8 5 (by decide)).seq <|
  (Move.write 8 6 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 7 (by decide))
noncomputable def machine (N B L t : ℕ) :=
  (router (packet N).block).andThenLin (Carry.onFirst (GaloisStreamSeal.machine B L t) (cap N))
theorem law (N B L t : ℕ) (reply key ad msg : W) (hr : reply.length≤N) (hk : key.length≤N)
    (ha : ad.length≤N) (hm : msg.length≤N) :
    (machine N B L t).run (encodeTuple [reply,key,ad,msg])=
      ((GaloisStreamSeal.machine B L t).run (encodeTuple [key,reply,ad,msg])).map (fun w => encodeTuple [w,key]) := by
  have perm : (router (packet N).block).run (encodeTuple [reply,key,ad,msg]) =
      PMF.pure (encodeTuple [encodeTuple [key,reply,ad,msg],key]) := by
    rw [run_move]
    · simp [packet,Move.read,Move.write,Move.copy,Move.seq,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
    · simp [GGM.length_encodeTuple',cap];omega
    · simp [packet,Move.read,Move.write,Move.copy,Move.seq,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
  rw [machine,Machine.run_andThenLin,perm,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by
    simp [cap,length_frame,GGM.length_encodeTuple'];omega)]
  rfl
def encode {t : ℕ} (z : Input × BitString t) := encodeTuple [PRF.funWord z.2,bytes z.1.ct]
noncomputable def typedBatch (g : Bits → Bits) (key : Bits) (v : NonceBytes) (L : ℕ) :=
  let x := initial (bits.symm key) v
  PRF.funWord (g x)++GaloisPayloadWire.stream L (fun i => g (GaloisVariableCounter.offset x (i+1)))
theorem bytes_law (B L t u : ℕ) (hw : t+u=128) (key : Bits) (v : NonceBytes) (p : Packet) (g : Bits → Bits)
    (ha : p.val.ad.length≤B) (hc : p.val.ct.length≤B) (fits : (p.val.ct.length+15)/16≤L) :
    let h := bits.symm key
    let x := initial h v
    (GaloisStreamSeal.machine B L t).run (encodeTuple [PRF.funWord key,typedBatch g key v L,bytes p.val.ad,bytes p.val.ct])=
      PMF.pure (encode (GaloisVariableRound.answer t u hw h x p (bits.symm ∘ g))) := by
  intro h x
  let f := fun i => g (GaloisVariableCounter.offset x (i+1))
  let ct := GaloisFreshStream.ciphertext p (GaloisPayloadWire.pads f)
  have hl : (GaloisPayloadWire.stream L f).length=128*L := by
    rw [GaloisPayloadWire.serial,bytes_len,List.length_ofFn];ring
  have hz := GaloisStreamSeal.encrypt B L t u hw key (g x) ct (bytes p.val.ct) (GaloisPayloadWire.stream L f)
    ha (by simpa [ct,GaloisFreshStream.ciphertext,GaloisFreshStream.pack] using hc) hl.le (GaloisPayloadWire.typed L p f fits)
  exact hz
end Foundations.GaloisRoundReply
