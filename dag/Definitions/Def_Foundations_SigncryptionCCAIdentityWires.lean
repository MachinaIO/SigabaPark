import Definitions.Def_Foundations_SigncryptionCrossOpen
import Definitions.Def_Foundations_SigncryptionCCATransport

/-! # Tape programs for both identity-bound signcryption CCA channels
The challenge port inserts the same fixed sender in both plaintexts. The
opening port forwards the ciphertext and saves the claimed sender until the
PKE challenger returns its canonical decryption result. -/
namespace Foundations.SigncryptionCCAIdentityWires
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
abbrev W := List Bool
def fields (B : ℕ) (q : W) := let s:=scan (cap B) q; (s.1,(scan (cap B) s.2).1)
theorem sizes (B : ℕ) (q : W) : (fields B q).1.length≤q.length ∧ (fields B q).2.length≤q.length :=
  ⟨(scan_length ..).1,(scan_length ..).1.trans (scan_length ..).2⟩
def req (B : ℕ) (sid : W) (encrypt : Bool) (q : W) : W × W :=
  let z:=fields B q
  if encrypt then (encodeTuple [encodeTuple [z.1,sid],encodeTuple [z.2,sid]],[])
  else (z.1,encodeTuple [z.2])

def first (B : ℕ) (sid : W) (enc : Bool) : Move (cap B) :=
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 4 3 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 5 3 (by decide) (by decide) (by decide)).seq <|
  if enc then (Move.literal 6 sid).seq <| (Move.write 7 4 (by decide)).seq <| (Move.write 7 6 (by decide)).seq <|
    (Move.write 9 5 (by decide)).seq <| (Move.literal 6 sid).seq <| (Move.write 9 6 (by decide)).seq <| (Move.write 10 7 (by decide)).seq <|
    (Move.write 10 9 (by decide)).seq <| (Move.write 1 10 (by decide)).seq (Move.write 1 11 (by decide))
  else (Move.write 6 5 (by decide)).seq <| (Move.write 1 4 (by decide)).seq (Move.write 1 6 (by decide))

theorem request (B : ℕ) (s q : W) (b : Bool) (hs : s.length≤B) (hq : q.length≤B) :
    (router (first B s b).block).run (encodeTuple [[],q])=PMF.pure (encodeTuple [(req B s b q).1,(req B s b q).2]) := by
  have nilPeel (x : W) : peel (false::x)=([],x) := rfl
  have h1:=scan_length (cap B) q
  have h2:=scan_length (cap B) (scan (cap B) q).2
  cases b <;> rw [run_move] <;> simp [first,req,fields,Move.seq,Move.read,Move.softRead,Move.write,Move.literal,
    inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,nilPeel,List.append_assoc] <;> unfold cap at * <;> try omega

def doneP (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq (Move.write 1 4 (by decide))
theorem doneLaw (B : ℕ) (z : W) (hz : z.length≤B+1) :
    (router (doneP B).block).run (encodeTuple [z])=PMF.pure (encodeTuple [z,[]]) := by
  rw [run_move] <;> simp [doneP,Move.seq,Move.read,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,
    peel_single,cap] <;> omega

noncomputable def last (B : ℕ) (enc : Bool) := if enc then router (doneP B).block
  else (SigncryptionSenderCheck.machine B).andThenLin (router (doneP B).block)

noncomputable def output (enc : Bool) (saved a : W) :=
  if enc then a else SigncryptionSenderCheck.opened (MultiTapeTM.unframe saved) a

theorem resume (B : ℕ) (s q a : W) (b : Bool) (hq : q.length≤B) (ha : a.length≤B) :
    (last B b).run (MultiTapeTM.frame a++(req B s b q).2)=
      PMF.pure (encodeTuple [output b (req B s b q).2 a,[]]) := by
  have h:=(sizes B q).2.trans hq
  cases b
  · change ((SigncryptionSenderCheck.machine B).andThenLin _).run (encodeTuple [a,(fields B q).2])=_
    rw [Machine.run_andThenLin,SigncryptionSenderCheck.run_machine _ _ _ h ha,PMF.pure_bind,
      doneLaw _ _ ((SigncryptionCrossOpen.openedLength _ _).trans (by omega))]
    simp [output,req,encodeTuple_single]
  · simpa [last,req,output,encodeTuple_single] using doneLaw B a (by omega)

theorem canonical (B : ℕ) (m n : W) (hm : m.length≤B) (hn : n.length≤B) :
    fields B (encodeTuple [m,n])=(m,n) := by
  have h (x : W) (hx : x.length≤B) : scan (cap B) (MultiTapeTM.frame x)=(x,[]) := by
    simpa using scan_frame x [] (cap B) (by unfold cap;omega)
  simp [fields,encodeTuple_cons,encodeTuple_nil,scan_frame m _ (cap B) (by unfold cap;omega),h n hn]

end Foundations.SigncryptionCCAIdentityWires
