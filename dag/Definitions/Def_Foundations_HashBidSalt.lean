import Definitions.Def_Foundations_XorTarget_Routes
import Definitions.Def_Foundations_RevocationTreeSetup

/-! # Uniformly salted hash commitments on a tape machine -/
namespace Foundations.HashBidSalt
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CSM TDFExchange
open LinearSigma.Generic (stage stage_run charge cost_stage)
abbrev W := List Bool
def beginRoute (b : ℕ) : Move (cap b) :=
  (Move.write 1 3 (by decide)).seq (Move.write 1 0 (by decide))
def hashRoute (b : ℕ) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 5 3).seq <|
  (Move.write 6 4 (by decide)).seq <|
  (Move.write 6 3 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq (Move.write 1 5 (by decide))

theorem begin_run (b : ℕ) (m : W) (hm : m.length ≤ b) :
    (router (beginRoute b).block).run m = PMF.pure (encodeTuple [[],m]) := by
  rw [run_move]
  · simp [beginRoute,Move.seq,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil]
  · simp [cap]; omega
  · simp [beginRoute,Move.seq,Move.write,inputStore,cap]; omega

theorem hash_run (b : ℕ) (r m : W) (hr : r.length ≤ b) (hm : m.length ≤ b) :
    (router (hashRoute b).block).run (encodeTuple [r,m]) =
      PMF.pure (encodeTuple [encodeTuple [m,r],r]) := by
  rw [run_move]
  · simp [hashRoute,Move.seq,Move.read,Move.copy,Move.write,inputStore,encodeTuple_cons,
      encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [encodeTuple_cons,encodeTuple_nil,cap]; omega
  · simp [hashRoute,Move.seq,Move.read,Move.copy,Move.write,inputStore,encodeTuple_cons,
      encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]; omega

noncomputable def finish (b : ℕ) (H : Machine) :=
  (router (hashRoute b).block).andThenLin (Carry.onFirst H (cap b))
noncomputable def commit (b n : ℕ) (H : Machine) :=
  stage b (beginRoute b) (RevocationTree.Setup.bits n) (finish b H)

theorem law (b n : ℕ) (hn : n ≤ b) (H : Machine) (m : W) (hm : m.length ≤ b) :
    (commit b n H).run m = (uniformWord n).bind fun r =>
      (H.run (encodeTuple [m,r])).map (fun c => encodeTuple [c,r]) := by
  apply stage_run _ _ _ _ _ _ [m] _ _ (begin_run b m hm) (RevocationTree.Setup.bits_run n)
  · simp [encodeTuple_cons,encodeTuple_nil,cap]; omega
  · intro r hr
    have hl : r.length ≤ b := (BitString.length_of_mem_support_uniformList hr).le.trans hn
    rw [finish,Machine.run_andThenLin,hash_run _ _ _ hl hm,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst]
    · rfl
    · simp [encodeTuple_cons,encodeTuple_nil,cap]; omega

theorem cost (b n : ℕ) (H : Machine) : (commit b n H).cost ≤
    charge b (GGMHM.KM * (3*n+2)^2) * (500000*(routeK*(b+1)^4)*(Carry.onFirstFactor (cap b)*H.cost)) := by
  have h := cost_stage b _ (beginRoute b) _ (finish b H) (by change 10 ≤ 100; decide) (RevocationTree.Setup.bits_cost n)
  apply h.trans
  apply Nat.mul_le_mul_left
  exact (Machine.cost_andThenLin_le_mul _ _).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (show (hashRoute b).block.weight ≤ 100 by change 37 ≤ 100; decide))) (Carry.cost_onFirst_le _ _))
end Foundations.HashBidSalt
