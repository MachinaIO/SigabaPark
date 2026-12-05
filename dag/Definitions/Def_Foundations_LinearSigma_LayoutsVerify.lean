import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! # Tuple layouts for the verify algorithm -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def verifyLayout0 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 1 22 (by decide))

theorem verifyLayout0_weight (B : ℕ) : (verifyLayout0 B).block.weight ≤ 100 := by
  simp only [verifyLayout0,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem verifyLayout0_run (B : ℕ) (pw y u c z : Word)
    (h_pw : pw.length ≤ B) (h_y : y.length ≤ B) (h_u : u.length ≤ B) (h_c : c.length ≤ B) (h_z : z.length ≤ B) :
    (router (verifyLayout0 B).block).run (encodeTuple [pw,y,u,c,z]) = PMF.pure (encodeTuple [encodeTuple [z],y,u,c,z]) := by
  rw [TDFExchange.run_move]
  · simp [verifyLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [verifyLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def verifyLayout1 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 1 22 (by decide))

theorem verifyLayout1_weight (B : ℕ) : (verifyLayout1 B).block.weight ≤ 100 := by
  simp only [verifyLayout1,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem verifyLayout1_run (B : ℕ) (zz y u c z : Word)
    (h_zz : zz.length ≤ B) (h_y : y.length ≤ B) (h_u : u.length ≤ B) (h_c : c.length ≤ B) (h_z : z.length ≤ B) :
    (router (verifyLayout1 B).block).run (encodeTuple [zz,y,u,c,z]) = PMF.pure (encodeTuple [encodeTuple [y,z],zz,y,u,c,z]) := by
  rw [TDFExchange.run_move]
  · simp [verifyLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [verifyLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def verifyLayout2 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 8).seq <|
  (Move.write 1 22 (by decide))

theorem verifyLayout2_weight (B : ℕ) : (verifyLayout2 B).block.weight ≤ 100 := by
  simp only [verifyLayout2,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem verifyLayout2_run (B : ℕ) (l zz y u c z : Word)
    (h_l : l.length ≤ B) (h_zz : zz.length ≤ B) (h_y : y.length ≤ B) (h_u : u.length ≤ B) (h_c : c.length ≤ B) (h_z : z.length ≤ B) :
    (router (verifyLayout2 B).block).run (encodeTuple [l,zz,y,u,c,z]) = PMF.pure (encodeTuple [encodeTuple [y],l,zz,u,c,z]) := by
  rw [TDFExchange.run_move]
  · simp [verifyLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [verifyLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def verifyLayout3 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 8).seq <|
  (Move.write 1 22 (by decide))

theorem verifyLayout3_weight (B : ℕ) : (verifyLayout3 B).block.weight ≤ 100 := by
  simp only [verifyLayout3,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem verifyLayout3_run (B : ℕ) (v l zz u c z : Word)
    (h_v : v.length ≤ B) (h_l : l.length ≤ B) (h_zz : zz.length ≤ B) (h_u : u.length ≤ B) (h_c : c.length ≤ B) (h_z : z.length ≤ B) :
    (router (verifyLayout3 B).block).run (encodeTuple [v,l,zz,u,c,z]) = PMF.pure (encodeTuple [encodeTuple [c,v],l,zz,u,z]) := by
  rw [TDFExchange.run_move]
  · simp [verifyLayout3,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [verifyLayout3,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def verifyLayout4 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 1 22 (by decide))

theorem verifyLayout4_weight (B : ℕ) : (verifyLayout4 B).block.weight ≤ 100 := by
  simp only [verifyLayout4,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem verifyLayout4_run (B : ℕ) (w l zz u z : Word)
    (h_w : w.length ≤ B) (h_l : l.length ≤ B) (h_zz : zz.length ≤ B) (h_u : u.length ≤ B) (h_z : z.length ≤ B) :
    (router (verifyLayout4 B).block).run (encodeTuple [w,l,zz,u,z]) = PMF.pure (encodeTuple [encodeTuple [l,w],zz,u,z]) := by
  rw [TDFExchange.run_move]
  · simp [verifyLayout4,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [verifyLayout4,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def verifyLayout5 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide))

theorem verifyLayout5_weight (B : ℕ) : (verifyLayout5 B).block.weight ≤ 100 := by
  simp only [verifyLayout5,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem verifyLayout5_run (B : ℕ) (b zz u z : Word)
    (h_b : b.length ≤ B) (h_zz : zz.length ≤ B) (h_u : u.length ≤ B) (h_z : z.length ≤ B) :
    (router (verifyLayout5 B).block).run (encodeTuple [b,zz,u,z]) = PMF.pure (encodeTuple [encodeTuple [u,z,b,zz]]) := by
  rw [TDFExchange.run_move]
  · simp [verifyLayout5,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [verifyLayout5,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def verifyLayout6 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide))

theorem verifyLayout6_weight (B : ℕ) : (verifyLayout6 B).block.weight ≤ 100 := by
  simp only [verifyLayout6,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem verifyLayout6_run (B : ℕ) (answer : Word)
    (h_answer : answer.length ≤ B) :
    (router (verifyLayout6 B).block).run (encodeTuple [answer]) = PMF.pure (encodeTuple [answer]) := by
  rw [TDFExchange.run_move]
  · simp [verifyLayout6,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [verifyLayout6,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega


end Foundations.LinearSigma.Generic
