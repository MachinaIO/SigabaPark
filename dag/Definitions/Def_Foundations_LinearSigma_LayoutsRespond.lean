import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! # Tuple layouts for the respond algorithm -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def respondLayout0 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 1 22 (by decide))

theorem respondLayout0_weight (B : ℕ) : (respondLayout0 B).block.weight ≤ 100 := by
  simp only [respondLayout0,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem respondLayout0_run (B : ℕ) (pw x y r c : Word)
    (h_pw : pw.length ≤ B) (h_x : x.length ≤ B) (h_y : y.length ≤ B) (h_r : r.length ≤ B) (h_c : c.length ≤ B) :
    (router (respondLayout0 B).block).run (encodeTuple [pw,x,y,r,c]) = PMF.pure (encodeTuple [encodeTuple [c,x],r]) := by
  rw [TDFExchange.run_move]
  · simp [respondLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [respondLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def respondLayout1 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide))

theorem respondLayout1_weight (B : ℕ) : (respondLayout1 B).block.weight ≤ 100 := by
  simp only [respondLayout1,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem respondLayout1_run (B : ℕ) (v r : Word)
    (h_v : v.length ≤ B) (h_r : r.length ≤ B) :
    (router (respondLayout1 B).block).run (encodeTuple [v,r]) = PMF.pure (encodeTuple [encodeTuple [r,v]]) := by
  rw [TDFExchange.run_move]
  · simp [respondLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [respondLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def respondLayout2 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide))

theorem respondLayout2_weight (B : ℕ) : (respondLayout2 B).block.weight ≤ 100 := by
  simp only [respondLayout2,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem respondLayout2_run (B : ℕ) (z : Word)
    (h_z : z.length ≤ B) :
    (router (respondLayout2 B).block).run (encodeTuple [z]) = PMF.pure (encodeTuple [z]) := by
  rw [TDFExchange.run_move]
  · simp [respondLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [respondLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega


end Foundations.LinearSigma.Generic
