import Definitions.Def_Foundations_CramerShoup_RouteSemantics
import Definitions.Def_Foundations_KeyExchange
import Definitions.Def_Foundations_TDF

/-! # Compiling the tuple interfaces of trapdoor-function key exchange -/
namespace Foundations.TDFExchange
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM Foundations.DHM Foundations.SchnorrM
set_option maxRecDepth 8192

def cap (b : ℕ) := 32*(b+1)

noncomputable def router {b : ℕ} (r : Route (cap b)) : Machine :=
  machB 0 (.nop 3) (.nop 3) r.prog (cap b)

theorem run_router {b : ℕ} (r : Route (cap b)) (x : List Bool) (hx : x.length ≤ cap b) :
    (router r).run x = PMF.pure (run r.prog (inputStore 0 x) 1) := by
  rw [router,run_machBX_zero r.shape,run_nop,run_nop,List.take_of_length_le (by omega)]
  have eq : Function.update (inputStore (0 : Fin 42) x) 2 [] = inputStore 0 x := by
    funext i
    by_cases hi : i = 2
    · subst i; simp [inputStore]
    · simp [hi]
  rw [eq]

theorem run_move {b : ℕ} (r : Move (cap b)) (x : List Bool) (hx : x.length ≤ cap b)
    (hr : r.ready (inputStore 0 x)) :
    (router r.block).run x = PMF.pure (r.act (inputStore 0 x) 1) := by
  rw [run_router _ _ hx,r.law _ hr]

def routeK := 40018*4000^4+1038*3^42*1300000^2

theorem cost_router {b : ℕ} (r : Route (cap b)) (hw : r.weight ≤ 100) :
    (router r).cost ≤ routeK*(b+1)^4 := by
  have h := Nat.mul_le_mul_right (cap b+1) hw
  have c := mach_cost_leX r.shape (by decide) (cap b) (4000*(b+1)) (1300000*(b+1))
    (by dsimp [cap] at *; omega) (by dsimp [cap] at *; omega)
  change (router r).cost ≤ _ at c
  calc
    _ ≤ _ := c
    _ = 40018*4000^4*(b+1)^4 + 1038*3^42*1300000^2*(b+1)^2 := by ring
    _ ≤ 40018*4000^4*(b+1)^4 + 1038*3^42*1300000^2*(b+1)^4 := by
      gcongr <;> first | omega | decide
    _ = _ := by rw [routeK,Nat.add_mul]

def first (b : ℕ) (new : List Bool) : Move (cap b) :=
  (Move.literal 3 new).seq <|
  (Move.write 1 3 (by decide))

theorem first_weight (b : ℕ) (new : List Bool) : (first b new).block.weight ≤ 100 := by change 6 ≤ 100; decide

theorem run_first (b : ℕ) (old new : List Bool)
    (hold : old.length ≤ b) (hnew : new.length ≤ b) :
    (router (first b new).block).run (encodeTuple [old]) = PMF.pure (encodeTuple [new]) := by
  rw [run_move]
  · simp [first,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [first,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def two (b : ℕ) (new : List Bool) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 6 new).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 5 (by decide))

theorem two_weight (b : ℕ) (new : List Bool) : (two b new).block.weight ≤ 100 := by change 40 ≤ 100; decide

theorem run_two (b : ℕ) (old new x y : List Bool)
    (hold : old.length ≤ b) (hnew : new.length ≤ b) (hx : x.length ≤ b) (hy : y.length ≤ b) :
    (router (two b new).block).run (encodeTuple [old,x,y]) = PMF.pure (encodeTuple [new,x,y]) := by
  rw [run_move]
  · simp [two,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [two,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def sample (b : ℕ) (new : List Bool) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 6 new).seq <|
  (Move.write 7 6 (by decide)).seq <|
  (Move.copy 8 4).seq <|
  (Move.write 7 8 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 4 (by decide))

theorem sample_weight (b : ℕ) (new : List Bool) : (sample b new).block.weight ≤ 100 := by change 38 ≤ 100; decide

theorem run_sample (b : ℕ) (old new pk : List Bool)
    (hold : old.length ≤ b) (hnew : new.length ≤ b) (hpk : pk.length ≤ b) :
    (router (sample b new).block).run (encodeTuple [old,pk]) = PMF.pure (encodeTuple [encodeTuple [new,pk],pk]) := by
  rw [run_move]
  · simp [sample,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [sample,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def evaluate (b : ℕ) (new : List Bool) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 6 new).seq <|
  (Move.write 7 6 (by decide)).seq <|
  (Move.write 7 4 (by decide)).seq <|
  (Move.copy 8 3).seq <|
  (Move.write 7 8 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 3 (by decide))

theorem evaluate_weight (b : ℕ) (new : List Bool) : (evaluate b new).block.weight ≤ 100 := by change 43 ≤ 100; decide

theorem run_evaluate (b : ℕ) (new x pk : List Bool)
    (hnew : new.length ≤ b) (hx : x.length ≤ b) (hpk : pk.length ≤ b) :
    (router (evaluate b new).block).run (encodeTuple [x,pk]) = PMF.pure (encodeTuple [encodeTuple [new,pk,x],x]) := by
  rw [run_move]
  · simp [evaluate,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [evaluate,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def unbox (b : ℕ) : Route (cap b) :=
  (Route.copy 30 0).seq (Route.decode.seq (Route.copy 1 31))

theorem unbox_weight (b : ℕ) : (unbox b).weight ≤ 100 := by change 27 ≤ 100; decide

theorem run_unbox (b : ℕ) (x : List Bool) (hx : x.length ≤ b) :
    (router (unbox b)).run x = PMF.pure (StreamCipher.dec1 x) := by
  rw [run_router _ _ (by unfold cap; omega)]
  simp only [unbox,Route.seq,run_seq,Route.copy,run_prim,Prim.apply,Function.update_self]
  rw [Route.decode_out] <;> simp [inputStore,cap] <;> omega

end Foundations.TDFExchange
