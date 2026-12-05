import Definitions.Def_Foundations_HORSTChallengeOpenings
import Definitions.Def_Foundations_TDFExchange_Routing
/-! # Tape routing for the adaptive HORST signing transcript
The first client stage sees only the root. Its chosen message is encoded and
signed against the retained tables, and the final client stage receives only
the signature, root and message. -/
namespace Foundations.HORSTForgeryWires
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
open MerkleTree HORSTChallengeOpenings
open HORST (Index)
open HORSTPathMachine (leaves node)
open HORSTManyPaths (n openings)
def pre (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <| (Move.copy 4 3).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <| (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <| (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <| (Move.write 1 6 (by decide)).seq <| (Move.write 1 7 (by decide)).seq (Move.write 1 4 (by decide))
def pack (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <| (Move.copy 8 3).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 9 3 (by decide)).seq <| (Move.write 9 4 (by decide)).seq <|
  (Move.write 9 5 (by decide)).seq <| (Move.write 9 6 (by decide)).seq <|
  (Move.write 1 9 (by decide)).seq <| (Move.write 1 7 (by decide)).seq (Move.write 1 8 (by decide))

theorem preLaw (B : ℕ) (r k xs ys : W) (h : ∀ v∈[r,k,xs,ys],v.length≤B) :
    (router (pre B).block).run (encodeTuple [r,k,xs,ys])=PMF.pure (encodeTuple [r,k,xs,ys,r]) := by
  have a:=h r (by simp);have b:=h k (by simp);have c:=h xs (by simp);have d:=h ys (by simp)
  rw [run_move] <;> simp [pre,Move.seq,Move.read,Move.copy,Move.write,inputStore,cap,
    encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc] <;> omega

theorem packLaw (B : ℕ) (m k xs ys r : W) (h : ∀ v∈[m,k,xs,ys,r],v.length≤B) :
    (router (pack B).block).run (encodeTuple [m,k,xs,ys,r])=PMF.pure (encodeTuple [encodeTuple [m,k,xs,ys],r,m]) := by
  have a:=h m (by simp);have b:=h k (by simp);have c:=h xs (by simp);have d:=h ys (by simp);have e:=h r (by simp)
  rw [run_move] <;> simp [pack,Move.seq,Move.read,Move.copy,Move.write,inputStore,cap,
    encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc] <;> omega

end Foundations.HORSTForgeryWires
