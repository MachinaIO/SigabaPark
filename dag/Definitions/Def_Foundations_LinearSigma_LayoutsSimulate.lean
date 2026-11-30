import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! # Tuple layouts for the simulate algorithm -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def simulateLayout0 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide))

theorem simulateLayout0_weight (B : ℕ) : (simulateLayout0 B).block.weight ≤ 100 := by
  simp only [simulateLayout0,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem simulateLayout0_run (B : ℕ) (pw y c : Word)
    (h_pw : pw.length ≤ B) (h_y : y.length ≤ B) (h_c : c.length ≤ B) :
    (router (simulateLayout0 B).block).run (encodeTuple [pw,y,c]) = PMF.pure (encodeTuple [encodeTuple [],y,c]) := by
  rw [TDFExchange.run_move]
  · simp [simulateLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [simulateLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def simulateLayout1 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide))

theorem simulateLayout1_weight (B : ℕ) : (simulateLayout1 B).block.weight ≤ 100 := by
  simp only [simulateLayout1,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem simulateLayout1_run (B : ℕ) (coins y c : Word)
    (h_coins : coins.length ≤ B) (h_y : y.length ≤ B) (h_c : c.length ≤ B) :
    (router (simulateLayout1 B).block).run (encodeTuple [coins,y,c]) = PMF.pure (encodeTuple [encodeTuple [coins],y,c]) := by
  rw [TDFExchange.run_move]
  · simp [simulateLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [simulateLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def simulateLayout2 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide))

theorem simulateLayout2_weight (B : ℕ) : (simulateLayout2 B).block.weight ≤ 100 := by
  simp only [simulateLayout2,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem simulateLayout2_run (B : ℕ) (r y c : Word)
    (h_r : r.length ≤ B) (h_y : y.length ≤ B) (h_c : c.length ≤ B) :
    (router (simulateLayout2 B).block).run (encodeTuple [r,y,c]) = PMF.pure (encodeTuple [encodeTuple [y,r],r,y,c]) := by
  rw [TDFExchange.run_move]
  · simp [simulateLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [simulateLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def simulateLayout3 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 1 22 (by decide))

theorem simulateLayout3_weight (B : ℕ) : (simulateLayout3 B).block.weight ≤ 100 := by
  simp only [simulateLayout3,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem simulateLayout3_run (B : ℕ) (l r y c : Word)
    (h_l : l.length ≤ B) (h_r : r.length ≤ B) (h_y : y.length ≤ B) (h_c : c.length ≤ B) :
    (router (simulateLayout3 B).block).run (encodeTuple [l,r,y,c]) = PMF.pure (encodeTuple [encodeTuple [y],l,r,c]) := by
  rw [TDFExchange.run_move]
  · simp [simulateLayout3,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [simulateLayout3,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def simulateLayout4 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide))

theorem simulateLayout4_weight (B : ℕ) : (simulateLayout4 B).block.weight ≤ 100 := by
  simp only [simulateLayout4,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem simulateLayout4_run (B : ℕ) (v l r c : Word)
    (h_v : v.length ≤ B) (h_l : l.length ≤ B) (h_r : r.length ≤ B) (h_c : c.length ≤ B) :
    (router (simulateLayout4 B).block).run (encodeTuple [v,l,r,c]) = PMF.pure (encodeTuple [encodeTuple [c,v],l,r]) := by
  rw [TDFExchange.run_move]
  · simp [simulateLayout4,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [simulateLayout4,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def simulateLayout5 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide))

theorem simulateLayout5_weight (B : ℕ) : (simulateLayout5 B).block.weight ≤ 100 := by
  simp only [simulateLayout5,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem simulateLayout5_run (B : ℕ) (w l r : Word)
    (h_w : w.length ≤ B) (h_l : l.length ≤ B) (h_r : r.length ≤ B) :
    (router (simulateLayout5 B).block).run (encodeTuple [w,l,r]) = PMF.pure (encodeTuple [encodeTuple [l,w],r]) := by
  rw [TDFExchange.run_move]
  · simp [simulateLayout5,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [simulateLayout5,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def simulateLayout6 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide))

theorem simulateLayout6_weight (B : ℕ) : (simulateLayout6 B).block.weight ≤ 100 := by
  simp only [simulateLayout6,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem simulateLayout6_run (B : ℕ) (b r : Word)
    (h_b : b.length ≤ B) (h_r : r.length ≤ B) :
    (router (simulateLayout6 B).block).run (encodeTuple [b,r]) = PMF.pure (encodeTuple [b,r]) := by
  rw [TDFExchange.run_move]
  · simp [simulateLayout6,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [simulateLayout6,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega


end Foundations.LinearSigma.Generic
