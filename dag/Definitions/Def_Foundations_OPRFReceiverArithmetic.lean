import Definitions.Def_Foundations_OPRFRegisterPower
import Definitions.Def_Foundations_SigmaParallel

/-! # Both online arithmetic phases of the §11.6.3 receiver
The first phase computes H(x)^r g^t. The last phase computes
(w/u^t)^(1/r) using two public Fermat exponents and four multiply-and-power
calls on the actual incoming words. Setting t to zero specializes both
machines to the first OPRF. -/
namespace Foundations.OPRFReceiverArithmetic
open SigabaNeo Cslib RSAHashWires RSAHashStages ShamirRoot
open OPRFRegisterPower (num)

noncomputable def call (ks : List ℕ) (arg : Expr) (M : Machine) := seq (route ks arg) (SigmaParallel.stage M)
noncomputable def bindOp (ks : List ℕ) (arg : Expr) (M : Machine) (k : Stage) := seq (save ks arg (SigmaParallel.stage M)) k

private theorem call_law (ks : List ℕ) (arg : Expr) (M : Machine) (ws : List (List Bool))
    (hs : ws.map List.length = ks) :
    (call ks arg M).M.run (encodeTuple ws) = M.run (eval id (encodeTuple ws) ws arg) :=
  followed _ _ _ _ (route_run ks arg ws hs)

private theorem bind_law (ks : List ℕ) (arg : Expr) (M : Machine) (k : Stage) (ws : List (List Bool))
    (hs : ws.map List.length = ks) : (bindOp ks arg M k).M.run (encodeTuple ws) =
    (M.run (eval id (encodeTuple ws) ws arg)).bind fun z => k.M.run (encodeTuple (z::ws)) := by
  rw [bindOp,seq,Machine.run_andThenLin,GQTape.save_law _ _ _ ws hs,PMF.bind_map];rfl

def powArg (s b e : Expr) := Expr.cat (.cat s b) e
def lit (w k : ℕ) := Expr.literal (num w k)
def dims (w : ℕ) (n : ℕ) := List.replicate n w

noncomputable def blind (w p : ℕ) :=
  bindOp (dims w 4) (powArg (lit w 1) (.reg 0) (.reg 2)) (OPRFRegisterPower.machine w p)
    (call (dims w 5) (powArg (.reg 0) (.reg 2) (.reg 4)) (OPRFRegisterPower.machine w p))

noncomputable def unblind (w p q : ℕ) :=
  bindOp (dims w 4) (powArg (lit w 1) (.reg 1) (lit w (q-1))) (OPRFRegisterPower.machine w p)
    (bindOp (dims w 5) (powArg (.reg 1) (.reg 0) (.reg 4)) (OPRFRegisterPower.machine w p)
      (bindOp (dims w 6) (powArg (lit w 1) (.reg 4) (lit w (q-2))) (OPRFRegisterPower.machine w q)
        (call (dims w 7) (powArg (lit w 1) (.reg 1) (.reg 0)) (OPRFRegisterPower.machine w p))))

def packet (w a b r t : ℕ) := encodeTuple [num w a,num w b,num w r,num w t]

theorem blind_run (w p a g r t : ℕ) (room : 2*p≤2^w) (hp : 1<p)
    (ha : a<p) (hg : g<p) (hr : r<2^w) (ht : t<2^w) :
    (blind w p).M.run (packet w a g r t) = PMF.pure (num w ((a^r%p)*g^t%p)) := by
  unfold blind packet
  rw [bind_law _ _ _ _ _ (by simp [num,dims])]
  simp only [powArg,lit,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,← List.append_assoc]
  change ((OPRFRegisterPower.machine w p).run (num w 1 ++ num w a ++ num w r)).bind _ = _
  rw [OPRFRegisterPower.run _ _ _ _ _ room hp ha hr,one_mul,PMF.pure_bind,
    call_law _ _ _ _ (by simp [num,dims])]
  simp only [powArg,lit,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,← List.append_assoc]
  exact OPRFRegisterPower.run _ _ _ _ _ room (Nat.mod_lt _ (by omega)) hg ht

theorem unblind_run (w p q z u r t : ℕ) (room : 2*p≤2^w) (hp : 1<p) (hq : 1<q) (qp : q≤p)
    (hz : z<p) (hu : u<p) (hr : r<q) (ht : t<2^w) :
    (unblind w p q).M.run (packet w z u r t) =
      PMF.pure (num w ((z*(u^(q-1)%p)^t%p)^(r^(q-2)%q)%p)) := by
  have qRoom : 2*q≤2^w := by omega
  unfold unblind packet
  rw [bind_law _ _ _ _ _ (by simp [num,dims])]
  simp only [powArg,lit,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,← List.append_assoc]
  change ((OPRFRegisterPower.machine w p).run (num w 1 ++ num w u ++ num w (q-1))).bind _ = _
  rw [OPRFRegisterPower.run _ _ _ _ _ room hp hu (by omega),one_mul,PMF.pure_bind,
    bind_law _ _ _ _ _ (by simp [num,dims])]
  simp only [powArg,lit,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,← List.append_assoc]
  change ((OPRFRegisterPower.machine w p).run (num w z ++ num w (u^(q-1)%p) ++ num w t)).bind _ = _
  rw [OPRFRegisterPower.run _ _ _ _ _ room hz (Nat.mod_lt _ (by omega)) ht,PMF.pure_bind,
    bind_law _ _ _ _ _ (by simp [num,dims])]
  simp only [powArg,lit,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,← List.append_assoc]
  change ((OPRFRegisterPower.machine w q).run (num w 1 ++ num w r ++ num w (q-2))).bind _ = _
  rw [OPRFRegisterPower.run _ _ _ _ _ qRoom hq hr (by omega),one_mul,PMF.pure_bind,
    call_law _ _ _ _ (by simp [num,dims])]
  simp only [powArg,lit,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,← List.append_assoc]
  simpa only [one_mul] using OPRFRegisterPower.run w p 1 (z*(u^(q-1)%p)^t%p) (r^(q-2)%q)
    room hp (Nat.mod_lt _ (by omega)) (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))

end Foundations.OPRFReceiverArithmetic
