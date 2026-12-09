import Definitions.Def_Foundations_OneAssociatedExchange

/-! Install the compiled encryption-to-signature exchange on a canonical
left/right runtime challenge. Only the challenge bit is fixed by the
reduction. All three input frames are read from the adversary. -/
namespace Foundations.OneAssociatedChoice
open SigabaNeo Tape Tape.Prog Cslib Turing MRoutine CSM TDFExchange
open OneAssociatedGame (W)
def route (B : ℕ) (right : Bool) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (if right then Move.write 1 4 (by decide) else Move.write 1 3 (by decide)).seq
    (Move.write 1 5 (by decide))
theorem pick (B : ℕ) (right : Bool) (l r d : W) (hl : l.length≤B) (hr : r.length≤B) (hd : d.length≤B) :
    (router (route B right).block).run (encodeTuple [l,r,d])=PMF.pure (encodeTuple [if right then r else l,d]) := by
  rw [run_move]
  · cases right <;> simp [route,Move.read,Move.write,Move.seq,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · cases right <;> simp [route,Move.read,Move.write,Move.seq,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
noncomputable def core (B : ℕ) (right : Bool) (p : Cipher.Params) (E : Impl Cipher.sig) (ke : W) :=
  (router (route B right).block).andThenLin (OneAssociatedRequest.machine B p E ke)
noncomputable def overhead (B e : ℕ) := 500000*(routeK*(B+1)^4)*OneAssociatedRequest.budget B e
theorem cost (B : ℕ) (right : Bool) (p : Cipher.Params) (E : Impl Cipher.sig) (ke : W) :
    (core B right p E ke).cost ≤ overhead B (E.machine Cipher.Alg.enc).cost := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ (OneAssociatedRequest.cost ..)
  apply Nat.mul_le_mul_left
  exact cost_router (route B right).block (by cases right <;> exact of_decide_eq_true rfl)
theorem challenge {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Cipher.Params) (E : Impl Cipher.sig)
    (B T lim : ℕ) (right : Bool) (ke l r d : W) (hp : (Cipher.paramsWord p).length≤B) (hk : ke.length≤B)
    (hl : l.length≤B) (hr : r.length≤B) (hd : d.length≤B) (ht : (E.machine Cipher.Alg.enc).time≤B)
    (hq : (encodeTuple [l,r,d]).length≤T)
    (bounded : ∀ x u z, z∈(O (0,x) u).support → z.1.length≤lim) :
    let M := core B right p E ke
    let q := encodeTuple [l,r,d]
    Relay.FwdRuns O (OneAssociatedExchange.handler M T lim) (Inline.layout q [] [])
      (fun u => (Cipher.enc p E ke (if right then r else l)).bind fun c => (O (0,encodeTuple [c,d]) u).map fun z =>
        let w := encodeTuple [c,z.1]
        (Inline.layout q w (encodeTuple [encodeTuple [w,d]]),z.2)) := by
  intro M q
  apply OneAssociatedExchange.native _ _ _ _ _ _ _ _ hq bounded
  rw [show M=core B right p E ke from rfl,core,Machine.run_andThenLin,pick B right l r d hl hr hd,PMF.pure_bind]
  exact OneAssociatedRequest.law _ _ _ _ _ _ hp hk (by split <;> assumption) hd ht
end Foundations.OneAssociatedChoice
