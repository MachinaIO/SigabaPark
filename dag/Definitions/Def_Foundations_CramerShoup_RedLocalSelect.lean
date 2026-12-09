import Definitions.Def_Foundations_CramerShoup_RedLine
import Definitions.Def_Foundations_CramerShoup_RedCollision

/-! # Selecting the real or rejecting decryption input

The two predicate machines operate on independent frames. The selector retains
the real decryption input only when the line predicate accepts and collision
detection returns the empty word.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

def localSwap : Route (Nb C) :=
  (Route.read 3 0).seq <| (Route.read 4 0).seq <| (Route.write 1 4).seq <|
  (Route.write 1 3).seq <| saveTail C

theorem run_localSwap (a b : List Bool) (rest : List (List Bool))
    (ha : a.length < Nb C) (hb : b.length < Nb C) (hx : (encodeTuple (a::b::rest)).length ≤ nn C) :
    ((localSwap C).machine C).run (encodeTuple (a::b::rest)) = PMF.pure (encodeTuple (b::a::rest)) := by
  rw [Route.run_machine_le C _ hx]
  simp only [localSwap,Route.seq,run_seq]
  rw [Route.run_read (o := 3) (i := 0) (by decide) (by decide) (by decide) _ a (encodeTuple (b::rest))
    (by simp [inputStore,encodeTuple_cons]) (by simp [inputStore]) (by simp [inputStore]) ha,
    Route.run_read (o := 4) (i := 0) (by decide) (by decide) (by decide) _ b (encodeTuple rest)
    (by simp [encodeTuple_cons]) (by simp [inputStore]) (by simp [inputStore]) hb,
    Route.run_write (o := 1) (i := 4) (by decide) _ [] b (by simp [inputStore]) (by simp) hb.le,
    Route.run_write (o := 1) (i := 3) (by decide) _ (MultiTapeTM.frame b) a (by simp) (by simp) ha.le,
    saveTail,NumberKit.run_moveN (by decide)]
  have hr : (encodeTuple rest).length ≤ nn C := by simp [encodeTuple_cons] at hx; omega
  simp [encodeTuple_cons,List.take_of_length_le hr]

def localSelect : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.equal 3 7 8).seq <|
  Move.choose 4 (Move.choose 8 (Move.copy 1 5) (Move.copy 1 6)) (Move.copy 1 6)

theorem run_localSelect (hit : List Bool) (ok : Bool) (real reject : List Bool)
    (hh : hit.length < Nb C) (hr : real.length < Nb C) (hd : reject.length < Nb C) :
    ((localSelect C).machine C).run (encodeTuple [hit,[ok],real,reject]) =
      PMF.pure (if ok = true ∧ hit = [] then real else reject) := by
  have hp := width_le_Sz C
  rw [Move.run_machine]
  · cases ok <;> by_cases h : hit = [] <;>
      simp [localSelect,Move.seq,Move.read,Move.copy,Move.equal,Move.choose,inputStore,
        encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,hd_cons,h,peel]
  · simp [encodeTuple_cons,encodeTuple_nil,nn,Nb] at *; omega
  · simp [localSelect,Move.seq,Move.read,Move.copy,Move.equal,Move.choose,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,hd_cons,hh,hr,hd,Nb,peel] at * <;> omega

theorem bounded_carry {F : CramerShoup.Comp → ℕ → Machine} (hf : Bounded F) :
    Bounded (fun C t => Carry.onFirst (F C t) (nn C)) := by
  obtain ⟨k,d,h⟩ := hf
  refine ⟨16052472*k,d+1,fun C t => ?_⟩
  have hn := nn_le C t
  have h1 := one_le_X C t
  have hfac : Carry.onFirstFactor (nn C) ≤ 16052472 * X C t := by unfold Carry.onFirstFactor; omega
  exact (Carry.cost_onFirst_le _ _).trans ((Nat.mul_le_mul hfac (h C t)).trans_eq (by rw [pow_succ]; ring))

noncomputable def localScreen :=
  (Carry.onFirst (lineM C) (nn C)).andThenLin (((localSwap C).machine C).andThenLin
    ((Carry.onFirst (collisionM C) (nn C)).andThenLin ((localSelect C).machine C)))

theorem bounded_localScreen : Bounded (fun C _ => localScreen C) := by
  apply Bounded.seq (bounded_carry bounded_lineM) (Bounded.seq _ (Bounded.seq
    (bounded_carry bounded_collisionM) (bounded_route localSelect ?_)))
  · exact ⟨KMX,4,fun C t => Route.cost C t _ (by change 8+(8+(5+(5+128))) ≤ 1000; decide)⟩
  · intro C; simp only [localSelect,Move.seq,Move.read,Move.copy,Move.equal,Move.choose,Route.seq,Route.read,Route.copy]; decide

theorem run_localScreen (line collision real reject hit : List Bool) (ok : Bool)
    (hL : (lineM C).run line = PMF.pure [ok]) (hC : (collisionM C).run collision = PMF.pure hit)
    (hl : line.length < Nb C) (hc : collision.length < Nb C) (hr : real.length < Nb C)
    (hd : reject.length < Nb C) (hh : hit.length < Nb C) :
    (localScreen C).run (encodeTuple [line,collision,real,reject]) =
      PMF.pure (if ok = true ∧ hit = [] then real else reject) := by
  have hw := width_le_Sz C
  have one : [ok].length < Nb C := by simp [Nb]; omega
  have len (xs : List (List Bool)) (a b c d : List Bool) (hxs : xs = [a,b,c,d])
      (a' : a.length < Nb C) (b' : b.length < Nb C) (c' : c.length < Nb C) (d' : d.length < Nb C) :
      (encodeTuple xs).length ≤ nn C := by
    rw [hxs]; simp [encodeTuple_cons,encodeTuple_nil,nn,Nb] at *; omega
  have carry (M : Machine) (arg : List Bool) (tail : List (List Bool)) (y : List Bool)
      (h : (encodeTuple (arg::tail)).length ≤ nn C) (hy : M.run arg = PMF.pure y) :
      (Carry.onFirst M (nn C)).run (encodeTuple (arg::tail)) = PMF.pure (encodeTuple (y::tail)) := by
    rw [encodeTuple_cons,Carry.run_onFirst M _ _ _ (by simpa only [encodeTuple_cons] using h),hy,PMF.pure_map]
    rfl
  rw [localScreen,Machine.run_andThenLin,carry _ _ _ _ (len _ _ _ _ _ rfl hl hc hr hd) hL,PMF.pure_bind,
    Machine.run_andThenLin,run_localSwap C _ _ _ one hc (len _ _ _ _ _ rfl one hc hr hd),PMF.pure_bind,
    Machine.run_andThenLin,carry _ _ _ _ (len _ _ _ _ _ rfl hc one hr hd) hC,PMF.pure_bind,
    run_localSelect C hit ok real reject hh hr hd]

end Foundations.CSM
