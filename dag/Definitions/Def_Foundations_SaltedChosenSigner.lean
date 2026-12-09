import Definitions.Def_Foundations_SaltedNativeSecurity

/-! # Signing with the challenger's salt in either collision reduction

The closed tape machine consumes a message, prescribed salt and private key.
It runs the native hash evaluator and base signer and returns the same framed
signature/salt reply as the honest oracle. -/
namespace Foundations.SaltedChosenSigner
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CSM TDFExchange
open SaltedSignatureTape (W payload prep prepare)

def pack (b : ℕ) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 8 4).seq <| (Move.write 6 3 (by decide)).seq <| (Move.write 6 4 (by decide)).seq <|
  (Move.write 7 6 (by decide)).seq <| (Move.write 7 8 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq (Move.write 1 5 (by decide))

theorem packed (b : ℕ) (m r sk : W) (hm : m.length≤b) (hr : r.length≤b) (hs : sk.length≤b) :
    (router (pack b).block).run (encodeTuple [m,r,sk]) =
      PMF.pure (encodeTuple [encodeTuple [encodeTuple [m,r],r],sk]) := by
  rw [run_move]
  · simp [pack,Move.seq,Move.read,Move.copy,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [cap,GGM.length_encodeTuple'];omega
  · simp [pack,Move.seq,Move.read,Move.copy,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap];omega

noncomputable def hashCall (b : ℕ) (H : Machine) := Carry.onFirst (Carry.onFirst H (cap b)) (cap b)
noncomputable def machine (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine) :=
  (router (pack b).block).andThenLin ((hashCall b H).andThenLin
    ((router (prep b (Signature.paramsWord p) mode).block).andThenLin
      (Carry.onFirst (RevocationTree.Call.single (s.machine Signature.Alg.sign)) (cap b))))

theorem law (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine)
    (m r sk d : W) (hp : (Signature.paramsWord p).length≤b) (hm : m.length≤b)
    (hr : r.length≤b) (hs : sk.length≤b) (ht : H.time≤b) (eval : H.run (encodeTuple [m,r])=PMF.pure d) :
    (machine p s mode b H).run (encodeTuple [m,r,sk]) =
      (Signature.sign p s sk (payload mode r d)).map (fun sig => encodeTuple [sig,r]) := by
  have hd : d.length≤b := (MLoop.length_le_time_of_mem_run H (encodeTuple [m,r]) d (by simp [eval])).trans ht
  have carry {X : Machine} (x y : W) (bound : (encodeTuple [x,y]).length≤cap b) :
      (Carry.onFirst X (cap b)).run (encodeTuple [x,y])=(X.run x).map fun o => encodeTuple [o,y] := by
    rw [encodeTuple_cons,Carry.run_onFirst _ _ _ (encodeTuple [y]) (by simpa only [encodeTuple_cons] using bound)]
    rfl
  have first := carry (X:=Carry.onFirst H (cap b)) (encodeTuple [encodeTuple [m,r],r]) sk (by simp [GGM.length_encodeTuple',cap];omega)
  have inner := carry (X:=H) (encodeTuple [m,r]) r (by simp [GGM.length_encodeTuple',cap];omega)
  have final := carry (X:=RevocationTree.Call.single (s.machine Signature.Alg.sign))
    (encodeTuple [Signature.paramsWord p,sk,payload mode r d]) r (by cases mode <;> simp [payload,GGM.length_encodeTuple',cap] <;> omega)
  rw [machine,Machine.run_andThenLin,packed b m r sk hm hr hs,PMF.pure_bind,Machine.run_andThenLin,hashCall,
    first,inner,eval,PMF.pure_map,PMF.pure_map,PMF.pure_bind,Machine.run_andThenLin,prepare b _ _ _ _ mode hp hr hd hs,
    PMF.pure_bind,final,RevocationTree.Call.single_run,Signature.sign,Glue.out1_eq_map s Signature.Alg.sign rfl]

theorem cost (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine) :
    let a := routeK*(b+1)^4
    let c := Carry.onFirstFactor (cap b)
    (machine p s mode b H).cost ≤ 500000*a*(500000*(c*(c*H.cost))*
      (500000*a*(c*RevocationTree.Call.singleCost (s.machine Signature.Alg.sign).cost))) := by
  intro a c
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (by exact of_decide_eq_true rfl)))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (Carry.cost_onFirst_le ..))))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (by cases mode <;> exact of_decide_eq_true rfl)))
    ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (RevocationTree.Call.single_cost _)))
end Foundations.SaltedChosenSigner
