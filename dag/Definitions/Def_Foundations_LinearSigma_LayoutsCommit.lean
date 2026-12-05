import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! # Tuple layouts for the commit algorithm -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def commitLayout0 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide))

theorem commitLayout0_weight (B : ℕ) : (commitLayout0 B).block.weight ≤ 100 := by
  simp only [commitLayout0,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem commitLayout0_run (B : ℕ) (pw x y : Word)
    (h_pw : pw.length ≤ B) (h_x : x.length ≤ B) (h_y : y.length ≤ B) :
    (router (commitLayout0 B).block).run (encodeTuple [pw,x,y]) = PMF.pure (encodeTuple [encodeTuple [],y]) := by
  rw [TDFExchange.run_move]
  · simp [commitLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [commitLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def commitLayout1 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide))

theorem commitLayout1_weight (B : ℕ) : (commitLayout1 B).block.weight ≤ 100 := by
  simp only [commitLayout1,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem commitLayout1_run (B : ℕ) (coins y : Word)
    (h_coins : coins.length ≤ B) (h_y : y.length ≤ B) :
    (router (commitLayout1 B).block).run (encodeTuple [coins,y]) = PMF.pure (encodeTuple [encodeTuple [coins],y]) := by
  rw [TDFExchange.run_move]
  · simp [commitLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [commitLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def commitLayout2 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide))

theorem commitLayout2_weight (B : ℕ) : (commitLayout2 B).block.weight ≤ 100 := by
  simp only [commitLayout2,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem commitLayout2_run (B : ℕ) (r y : Word)
    (h_r : r.length ≤ B) (h_y : y.length ≤ B) :
    (router (commitLayout2 B).block).run (encodeTuple [r,y]) = PMF.pure (encodeTuple [encodeTuple [y,r],r]) := by
  rw [TDFExchange.run_move]
  · simp [commitLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [commitLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def commitLayout3 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide))

theorem commitLayout3_weight (B : ℕ) : (commitLayout3 B).block.weight ≤ 100 := by
  simp only [commitLayout3,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem commitLayout3_run (B : ℕ) (b r : Word)
    (h_b : b.length ≤ B) (h_r : r.length ≤ B) :
    (router (commitLayout3 B).block).run (encodeTuple [b,r]) = PMF.pure (encodeTuple [b,r]) := by
  rw [TDFExchange.run_move]
  · simp [commitLayout3,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [commitLayout3,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega


end Foundations.LinearSigma.Generic
