import Definitions.Def_Foundations_SaltCollisionOutput

/-! # Tape extraction of the forged salt and message

The external enhanced collision challenger receives a pair. The machine
validates the outer forgery and the nested signature tuple independently and
recovers the same two defaulted fields as the native experiment. -/
namespace Foundations.EnhancedSaltOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog CSM TDFExchange
open SaltCollisionOutput (field)
open SaltedTargetRelay (W)
open LinearSigma.Generic (stage stage_run)

def dup (b : ℕ) : Move (cap b) :=
  (Move.copy 3 0).seq <| (Move.write 1 3 (by decide)).seq (Move.write 1 0 (by decide))
def swap (b : ℕ) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq (Move.write 1 3 (by decide))

theorem dupLaw (b : ℕ) (x : W) (h : x.length≤b) :
    (router (dup b).block).run x=PMF.pure (encodeTuple [x,x]) := by
  rw [run_move]
  · simp [dup,Move.copy,Move.write,Move.seq,inputStore,encodeTuple_cons,encodeTuple_nil]
  · unfold cap;omega
  · simp [dup,Move.copy,Move.write,Move.seq,inputStore,cap];omega

theorem swapLaw (b : ℕ) (x y : W) (hx : x.length≤b) (hy : y.length≤b) :
    (router (swap b).block).run (encodeTuple [x,y])=PMF.pure (encodeTuple [y,x]) := by
  rw [run_move]
  · simp [swap,Move.seq,Move.read,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [swap,Move.seq,Move.read,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,cap];omega

noncomputable def salt (b : ℕ) :=
  let M := router (SaltCollisionOutput.route b false).block
  M.andThenLin M
noncomputable def machine (b : ℕ) :=
  stage b (dup b) (router (SaltCollisionOutput.route b true).block)
    ((router (swap b).block).andThenLin (Carry.onFirst (salt b) (cap b)))

theorem fieldLength (first : Bool) (x : W) : (field first x).length≤x.length :=
  SchnorrID.length_getD_decodeTuple_le ..

theorem law (b : ℕ) (w : W) (h : w.length≤b) :
    (machine b).run w=PMF.pure (encodeTuple [(SaltedRawSecurity.pick w).2.1,(SaltedRawSecurity.pick w).1]) := by
  let m := field true w
  let v := field false w
  have hm : m.length≤b := (fieldLength true w).trans h
  have hv := (fieldLength false w).trans h
  have inn : (salt b).run w=PMF.pure (field false v) := by
    rw [salt,Machine.run_andThenLin,SaltCollisionOutput.law _ _ _ h,PMF.pure_bind,SaltCollisionOutput.law _ _ _ hv]
  have hh := stage_run b (dup b) _ ((router (swap b).block).andThenLin (Carry.onFirst (salt b) (cap b))) w w [w] (PMF.pure m)
    (fun _ => PMF.pure (encodeTuple [field false v,m])) (dupLaw b w h) (SaltCollisionOutput.law b true w h)
    (by simp [GGM.length_encodeTuple',cap];omega)
    (by intro a ha;obtain rfl : a=m := by simpa using ha
        rw [Machine.run_andThenLin,swapLaw b m w hm h,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst,inn,PMF.pure_map]
        · rfl
        · simp [encodeTuple_cons,encodeTuple_nil,cap];omega)
  rw [PMF.pure_bind] at hh
  exact hh
def budget (b : ℕ) :=
  let R := routeK*(b+1)^4
  LinearSigma.Generic.charge b R * (500000*R*(Carry.onFirstFactor (cap b)*(500000*R*R)))

theorem cost (b : ℕ) : (machine b).cost≤budget b := by
  let R := routeK*(b+1)^4
  have hf := SaltCollisionOutput.cost b false
  have inner : (salt b).cost≤500000*R*R :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) hf)
  have carry := (Carry.cost_onFirst_le (salt b) (cap b)).trans (Nat.mul_le_mul_left _ inner)
  have swapCost : (router (swap b).block).cost≤R := cost_router _ (by exact of_decide_eq_true rfl)
  apply (LinearSigma.Generic.cost_stage b R (dup b) _ _ (by exact of_decide_eq_true rfl)
    (SaltCollisionOutput.cost b true)).trans
  exact Nat.mul_le_mul_left _ ((Machine.cost_andThenLin_le_mul _ _).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ swapCost) carry))

end Foundations.EnhancedSaltOutput
