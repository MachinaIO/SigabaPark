import Definitions.Def_Foundations_SigncryptionSenderCheck
import Definitions.Def_Foundations_EncryptThenSignRecipients
import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Base
/-! # Cross-sender verification and decryption tape routing
The caller supplies the sender's verification key and claimed identity along
with the ciphertext and signature. The recipient key and identity are fixed. -/
namespace Foundations.SigncryptionCrossWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
abbrev W := List Bool
def first (B : ℕ) (sp pp sk rid : W) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 7 5).seq <| (Move.literal 8 rid).seq <| (Move.literal 9 sp).seq <|
  (Move.literal 10 pp).seq <| (Move.literal 11 sk).seq <|
  (Move.write 12 5 (by decide)).seq <| (Move.write 12 8 (by decide)).seq <|
  (Move.write 13 9 (by decide)).seq <| (Move.write 13 3 (by decide)).seq <|
  (Move.write 13 12 (by decide)).seq <| (Move.write 13 6 (by decide)).seq <|
  (Move.write 14 10 (by decide)).seq <| (Move.write 14 11 (by decide)).seq <|
  (Move.write 14 7 (by decide)).seq <| (Move.write 1 13 (by decide)).seq <|
  (Move.write 1 14 (by decide)).seq (Move.write 1 4 (by decide))

def ver (sp rid vk c sig : W) := encodeTuple [sp,vk,encodeTuple [c,rid],sig]
def dec (pp sk c : W) := encodeTuple [pp,sk,c]
theorem firstLaw (B : ℕ) (sp pp sk rid vk sid c sig : W)
    (h : ∀ z∈[sp,pp,sk,rid,vk,sid,c,sig],z.length≤B) :
    (router (first B sp pp sk rid).block).run (encodeTuple [vk,sid,c,sig]) =
      PMF.pure (encodeTuple [ver sp rid vk c sig,dec pp sk c,sid]) := by
  have hs : sig.length ≤ B := h sig (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  rw [run_move] <;> simp [first,ver,dec,Move.read,Move.seq,Move.literal,Move.copy,Move.write,
    inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def rotate (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <| (Move.write 1 5 (by decide)).seq (Move.write 1 3 (by decide))
theorem rotateLaw (B : ℕ) (a b c : W) (ha : a.length≤B) (hb : b.length≤8*(B+1)) (hc : c.length≤B) :
    (router (rotate B).block).run (encodeTuple [a,b,c])=PMF.pure (encodeTuple [b,c,a]) := by
  rw [run_move] <;> simp [rotate,Move.read,Move.seq,Move.write,inputStore,encodeTuple_cons,
    encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def pack (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 6 3 (by decide)).seq <| (Move.write 6 4 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq (Move.write 1 5 (by decide))
theorem packLaw (B : ℕ) (a b c : W) (ha : a.length≤B) (hb : b.length≤B) (hc : c.length≤B) :
    (router (pack B).block).run (encodeTuple [a,b,c])=PMF.pure (encodeTuple [encodeTuple [a,b],c]) := by
  rw [run_move] <;> simp [pack,Move.read,Move.seq,Move.write,inputStore,encodeTuple_cons,
    encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def guardM (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 5 [true]).seq <| (Move.equal 4 5 6).seq <|
  Move.choose 6 (Move.copy 1 3) (Move.literal 1 [false])
theorem guardLaw (B : ℕ) (m v : W) (hm : m.length≤B+1) (hv : v.length≤B) :
    (router (guardM B).block).run (encodeTuple [m,v])=PMF.pure (if v=[true] then m else [false]) := by
  by_cases eq : v=[true] <;> rw [run_move] <;> simp [guardM,Move.read,Move.seq,Move.literal,Move.choose,
    Move.copy,Move.equal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap,SigabaNeo.Tape.hd,eq,show peel [true,true,false]=([true],[]) from rfl] <;> try omega
end Foundations.SigncryptionCrossWire
