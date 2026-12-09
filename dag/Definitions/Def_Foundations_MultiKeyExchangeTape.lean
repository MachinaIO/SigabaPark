import Definitions.Def_Foundations_MultiKeyScheduleTape
import Definitions.Def_Foundations_MultiKeyReplyFormat

/-! Request and response machines for a fixed public challenge index. Both
local encryptions use independent fresh coins; an empty dummy request to
either local encryptor always yields the empty word. -/
namespace Foundations.MultiKeyExchangeTape
set_option maxRecDepth 4096
open SigabaNeo SigabaNeo.Tape.Prog Cslib Probability.PMF Turing NonceSealTape MultiKeyReplyFormat

def left (q s : W) : W := if !s.isEmpty && !s.headD false && !s.tail.headD false then q else []
def right (q s : W) : W := if !s.headD false && s.tail.headD false then q else []
def host (q s : W) : W := if s.headD false then q else []

noncomputable def prepare (N : ℕ) := (MultiKeyScheduleTape.machine N).andThenLin (saveM N)

theorem prepare_law (N : ℕ) (s q : W) (hs : s.length≤N) (hq : q.length≤N) :
    (prepare N).run (encodeTuple [s,q]) = PMF.pure (encodeTuple [host q s,encodeTuple [left q s,right q s,s.tail.tail]]) := by
  rw [prepare,Machine.run_andThenLin,MultiKeyScheduleTape.run_word _ _ _ hs hq,PMF.pure_bind]
  apply save_law
  · split <;> simp_all
  · split <;> simp_all
  · split <;> simp_all
  · simp;omega

noncomputable def reply (p : Cipher.Params) (I : Impl Cipher.sig) (T N : ℕ) :=
  (rotateM N).andThenLin ((Carry.onFirst (MultiKeyLocalTape.machine p I false T) (width N)).andThenLin
    ((swapM N).andThenLin ((Carry.onFirst (MultiKeyLocalTape.machine p I true T) (width N)).andThenLin (finishM N))))

noncomputable def localLaw (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (q : W) : PMF W :=
  match CPACipher.lorPair p b q with
  | none => PMF.pure []
  | some m => Cipher.cipherLaw p I m

theorem on4 (M : Machine) (N : ℕ) (a b c d : W) (ha : a.length≤N) (hb : b.length≤N)
    (hc : c.length≤N) (hd : d.length≤N) :
    (Carry.onFirst M (width N)).run (encodeTuple [a,b,c,d])=(M.run a).map (fun w => encodeTuple [w,b,c,d]) := by
  exact Carry.run_onFirst M (width N) a (encodeTuple [b,c,d])
    (by simp [encodeTuple_cons,encodeTuple_nil,SigabaNeo.Tape.Prog.length_frame,width];omega)

theorem reply_law (p : Cipher.Params) (I : Impl Cipher.sig) (T N : ℕ) (a l r s : W)
    (ha : a.length≤N) (hl : l.length≤T) (hr : r.length≤T) (hs : s.length≤N) (ht : T≤N)
    (hm : ∀ b, (MultiKeyLocalTape.machine p I b T).time≤N) :
    (reply p I T N).run (encodeTuple [a,l,r,s]) =
      (localLaw p I false l).bind (fun u => (localLaw p I true r).map (fun v => encodeTuple [first v u a,s])) := by
  let L := MultiKeyLocalTape.machine p I false T
  let R := MultiKeyLocalTape.machine p I true T
  have hL : L.run l=localLaw p I false l := MultiKeyLocalTape.law p I false T l hl
  have hR : R.run r=localLaw p I true r := MultiKeyLocalTape.law p I true T r hr
  rw [←hL,←hR,reply,Machine.run_andThenLin,rotate_law _ _ _ _ _ ha (hl.trans ht) (hr.trans ht) hs,
    PMF.pure_bind,Machine.run_andThenLin,on4 _ _ _ _ _ _ (hl.trans ht) (hr.trans ht) ha hs,PMF.bind_map]
  apply bind_congr_on_support
  intro u hu
  have hu' := (ElGamalM.length_le_time_of_mem L _ u hu).trans (hm false)
  dsimp only [Function.comp_apply]
  rw [Machine.run_andThenLin,swap_law _ _ _ _ _ hu' (hr.trans ht) ha hs,PMF.pure_bind,
    Machine.run_andThenLin,on4 _ _ _ _ _ _ (hr.trans ht) hu' ha hs,PMF.bind_map,← PMF.bind_pure_comp]
  apply bind_congr_on_support
  intro v hv
  exact finish_law _ _ _ _ _ ((ElGamalM.length_le_time_of_mem R _ v hv).trans (hm true)) hu' ha hs

def postBudget (p : Cipher.Params) (T N e : ℕ) :=
  let fmt := glueBudget N
  let localCost := Carry.onFirstFactor (width N)*MultiKeyLocalTape.budget p T e
  500000*fmt*(500000*localCost*(500000*fmt*(500000*localCost*fmt)))

theorem chain (A B : Machine) {a b : ℕ} (ha : A.cost≤a) (hb : B.cost≤b) :
    (A.andThenLin B).cost ≤ 500000*a*b :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)

theorem pre_cost (N : ℕ) : (prepare N).cost ≤ 500000*glueBudget N*glueBudget N :=
  chain _ _ (MultiKeyScheduleTape.cost _) (save_cost _)

theorem post_cost (p : Cipher.Params) (I : Impl Cipher.sig) (T N : ℕ) :
    (reply p I T N).cost ≤ postBudget p T N (I.machine Cipher.Alg.enc).cost := by
  have h (b) := (Carry.cost_onFirst_le (MultiKeyLocalTape.machine p I b T) (width N)).trans
    (Nat.mul_le_mul_left _ (MultiKeyLocalTape.cost p I b T))
  exact chain _ _ (rotate_cost _) (chain _ _ (h false) (chain _ _ (swap_cost _)
    (chain _ _ (h true) (finish_cost _))))

end Foundations.MultiKeyExchangeTape
