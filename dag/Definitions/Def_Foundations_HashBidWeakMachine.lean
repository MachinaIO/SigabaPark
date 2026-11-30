import Definitions.Def_Foundations_HashBidSalt
import Definitions.Def_Foundations_HashBidMachine
import Definitions.Def_Foundations_CramerShoup_Scan

/-! # Two-hash commitment on the tape backend
The hash evaluators take the opening and return a digest and an encoded
residue respectively. Both receive the same uniformly sampled opening. -/
namespace Foundations.HashBidWeakMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CSM TDFExchange
open LinearSigma.Generic (stage stage_run charge cost_stage)
open AdditivePad
abbrev W := List Bool

def firstRoute (b : ℕ) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 5 4).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 5 (by decide))
theorem first_run (b : ℕ) (m r : W) (hm : m.length ≤ b) (hr : r.length ≤ b) :
    (router (firstRoute b).block).run (encodeTuple [m,r]) = PMF.pure (encodeTuple [r,m,r]) := by
  rw [run_move]
  all_goals simp [firstRoute,Move.seq,Move.read,Move.copy,Move.write,Move.takeWord,inputStore,
    encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> try omega

def secondRoute (b : ℕ) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 3 (by decide))
theorem second_run (b : ℕ) (c m r : W) (hc : c.length ≤ b) (hm : m.length ≤ b) (hr : r.length ≤ b) :
    (router (secondRoute b).block).run (encodeTuple [c,m,r]) = PMF.pure (encodeTuple [r,m,c]) := by
  rw [run_move]
  all_goals simp [secondRoute,Move.seq,Move.read,Move.copy,Move.write,Move.takeWord,inputStore,
    encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> try omega

def addRoute (b : ℕ) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.takeWord 3 4 (by decide) (cap b) le_rfl).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 5 (by decide))
theorem add_run (b : ℕ) (t m c : W) (ht : t.length ≤ b) (hm : m.length ≤ b) (hc : c.length ≤ b) :
    (router (addRoute b).block).run (encodeTuple [t,m,c]) = PMF.pure (encodeTuple [t++m,c]) := by
  rw [run_move]
  all_goals simp [addRoute,Move.seq,Move.read,Move.copy,Move.write,Move.takeWord,inputStore,
    encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> try omega
  rw [List.take_of_length_le (by omega)]

noncomputable def arithmetic (b q : ℕ) :=
  (router (addRoute b).block).andThenLin (Carry.onFirst (machine q false) (cap b))
noncomputable def evaluate (b q : ℕ) (h g : Machine) :=
  stage b (firstRoute b) h (stage b (secondRoute b) g (arithmetic b q))
theorem eval_law (b q : ℕ) (hq : 1<q) (hw : width q ≤ b) (m v : ℕ) (hm : m<q) (hv : v<q)
    (h g : Machine) (r c : W) (hr : r.length ≤ b) (hc : c.length ≤ b)
    (hh : h.run r = PMF.pure c) (hg : g.run r = PMF.pure (word q v)) :
    (evaluate b q h g).run (encodeTuple [word q m,r]) = PMF.pure (HashBidMachine.layout q ((m+v)%q) c) := by
  have len (n : ℕ) : (word q n).length ≤ b := by simpa [word] using hw
  have last : (arithmetic b q).run (encodeTuple [word q v,word q m,c]) = PMF.pure (HashBidMachine.layout q ((m+v)%q) c) := by
    rw [arithmetic,Machine.run_andThenLin,add_run b _ _ _ (len _) (len _) hc,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst]
    · rw [run_machine _ (by omega) false _ _ hv hm,PMF.pure_map]
      simp [HashBidMachine.layout,multiplier,Nat.mod_eq_of_lt hq,Nat.add_comm,encodeTuple_cons]
    · simp [word,encodeTuple_cons,encodeTuple_nil,cap]; omega
  have tail : (stage b (secondRoute b) g (arithmetic b q)).run (encodeTuple [c,word q m,r]) =
      PMF.pure (HashBidMachine.layout q ((m+v)%q) c) := by
    have hs := stage_run b (secondRoute b) g (arithmetic b q) _ _ [word q m,c] _
      (fun _ => PMF.pure (HashBidMachine.layout q ((m+v)%q) c)) (second_run _ _ _ _ hc (len _) hr) hg
      (by simp [word,encodeTuple_cons,encodeTuple_nil,cap]; omega) (by intro x hx; rw [PMF.mem_support_pure_iff] at hx; subst x; exact last)
    simpa using hs
  have hs := stage_run b (firstRoute b) h _ _ _ [word q m,r] _
    (fun _ => PMF.pure (HashBidMachine.layout q ((m+v)%q) c)) (first_run _ _ _ (len _) hr) hh
    (by simp [word,encodeTuple_cons,encodeTuple_nil,cap]; omega) (by intro x hx; rw [PMF.mem_support_pure_iff] at hx; subst x; exact tail)
  simpa [evaluate] using hs

def evalCost (b q h g : ℕ) := charge b h * (charge b g * (500000*(routeK*(b+1)^4)*
    (Carry.onFirstFactor (cap b)*((8018*20^4+1038*3^42*63000^2)*(width q+1)^4))))
theorem eval_cost (b q : ℕ) (h g : Machine) : (evaluate b q h g).cost ≤ evalCost b q h.cost g.cost := by
  apply (cost_stage _ _ _ _ _ (show (firstRoute b).block.weight ≤ 100 by change 32 ≤ 100; decide) le_rfl).trans
  apply Nat.mul_le_mul_left
  apply (cost_stage _ _ _ _ _ (show (secondRoute b).block.weight ≤ 100 by change 39 ≤ 100; decide) le_rfl).trans
  apply Nat.mul_le_mul_left
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (show (addRoute b).block.weight ≤ 100 by change 36 ≤ 100; decide)))
    ((Carry.cost_onFirst_le _ _).trans (Nat.mul_le_mul_left _ (AdditivePad.cost q false)))

theorem uniform_law (b q n : ℕ) (hn : n ≤ b) (hq : 1<q) (hw : width q ≤ b)
    (h g : Machine) (H : W → W) (G : W → Fin q) (m : Fin q)
    (hh : ∀ r, r.length = n → h.run r = PMF.pure (H r) ∧ (H r).length ≤ b)
    (hg : ∀ r, r.length = n → g.run r = PMF.pure (word q (G r).val)) :
    (HashBidSalt.commit b n (evaluate b q h g)).run (word q m.val) =
      (uniformWord n).map (fun r => encodeTuple [HashBidMachine.layout q ((m.val+(G r).val)%q) (H r),r]) := by
  rw [HashBidSalt.law _ _ hn _ _ (by simpa [word] using hw),← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  have len := BitString.length_of_mem_support_uniformList hr
  rw [eval_law b q hq hw _ _ m.isLt (G r).isLt h g r (H r) (len.le.trans hn) (hh r len).2 (hh r len).1 (hg r len)]
  rw [PMF.pure_map]; rfl

end Foundations.HashBidWeakMachine
