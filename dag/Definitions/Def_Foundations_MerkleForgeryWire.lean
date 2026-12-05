import Definitions.Def_Foundations_EncryptThenSignOutput

/-! # Merkle indexed-forgery tape encoding
The stateless forger returns a message with an index and an indexed signature.
The terminal machine moves that index into the signed message and preserves
the signature bytes. Its behavior on a canonical forgery is deterministic. -/
namespace Foundations.MerkleForgeryWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing CSM TDFExchange
abbrev W := List Bool

def route (B : ℕ) : Move (cap B) :=
  (Move.softRead 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 5 4 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 6 4 (by decide) (by decide) (by decide)).seq <|
  (Move.write 7 3 (by decide)).seq <| (Move.write 7 5 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq (Move.write 1 6 (by decide))

def candidate (B : ℕ) (w : W) :=
  let z:=scan (cap B) w
  let s:=scan (cap B) ((scan (cap B) z.2).1)
  encodeTuple [encodeTuple [z.1,s.1],(scan (cap B) s.2).1]

theorem law (B : ℕ) (w : W) (hw : w.length≤B) :
    (router (route B).block).run w=PMF.pure (candidate B w) := by
  have h:=scan_length (cap B) w
  have j:=scan_length (cap B) (scan (cap B) w).2
  have k:=scan_length (cap B) (scan (cap B) (scan (cap B) w).2).1
  have l:=scan_length (cap B) (scan (cap B) (scan (cap B) (scan (cap B) w).2).1).2
  rw [run_move]
  · simp [route,candidate,Move.seq,Move.softRead,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil]
  · unfold cap;omega
  · simp [route,Move.seq,Move.softRead,Move.write,inputStore,cap];unfold cap at *;omega

theorem canonical (B : ℕ) (m r a : W) (hw : (encodeTuple [m,encodeTuple [r,a]]).length≤B) :
    candidate B (encodeTuple [m,encodeTuple [r,a]])=encodeTuple [encodeTuple [m,r],a] := by
  simp only [PRFMAC.length_two] at hw
  have hm : m.length<cap B := by unfold cap;omega
  have hr : r.length<cap B := by unfold cap;omega
  have ha : a.length<cap B := by unfold cap;omega
  have hi : (encodeTuple [r,a]).length<cap B := by rw [PRFMAC.length_two];unfold cap;omega
  simp only [candidate,encodeTuple_cons,encodeTuple_nil,List.append_nil] at *
  have one (x : W) (h : x.length<cap B) : scan (cap B) (MultiTapeTM.frame x)=(x,[]) := by
    simpa using scan_frame x [] (cap B) h
  simp only [scan_frame _ _ _ hm,one _ hi,scan_frame _ _ _ hr,one _ ha]

theorem cost (B : ℕ) : (router (route B).block).cost≤routeK*(B+1)^4 :=
  cost_router _ (by exact of_decide_eq_true rfl)
end Foundations.MerkleForgeryWire
