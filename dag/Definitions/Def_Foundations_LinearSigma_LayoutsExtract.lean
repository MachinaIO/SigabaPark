import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! # Tuple layouts for the extract algorithm -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def extractLayout0 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 6).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 8).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 7).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 22 9).seq <|
  (Move.write 1 22 (by decide))

theorem extractLayout0_weight (B : ℕ) : (extractLayout0 B).block.weight ≤ 100 := by
  simp only [extractLayout0,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem extractLayout0_run (B : ℕ) (pw y u c z d s : Word)
    (h_pw : pw.length ≤ B) (h_y : y.length ≤ B) (h_u : u.length ≤ B) (h_c : c.length ≤ B) (h_z : z.length ≤ B) (h_d : d.length ≤ B) (h_s : s.length ≤ B) :
    (router (extractLayout0 B).block).run (encodeTuple [pw,y,u,c,z,d,s]) = PMF.pure (encodeTuple [encodeTuple [c,d],z,s]) := by
  rw [TDFExchange.run_move]
  · simp [extractLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [extractLayout0,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def extractLayout1 (B : ℕ) : Move (cap B) :=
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

theorem extractLayout1_weight (B : ℕ) : (extractLayout1 B).block.weight ≤ 100 := by
  simp only [extractLayout1,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem extractLayout1_run (B : ℕ) (h z s : Word)
    (h_h : h.length ≤ B) (h_z : z.length ≤ B) (h_s : s.length ≤ B) :
    (router (extractLayout1 B).block).run (encodeTuple [h,z,s]) = PMF.pure (encodeTuple [encodeTuple [h],z,s]) := by
  rw [TDFExchange.run_move]
  · simp [extractLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [extractLayout1,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def extractLayout2 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 5).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide))

theorem extractLayout2_weight (B : ℕ) : (extractLayout2 B).block.weight ≤ 100 := by
  simp only [extractLayout2,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem extractLayout2_run (B : ℕ) (j z s : Word)
    (h_j : j.length ≤ B) (h_z : z.length ≤ B) (h_s : s.length ≤ B) :
    (router (extractLayout2 B).block).run (encodeTuple [j,z,s]) = PMF.pure (encodeTuple [encodeTuple [z,s],j]) := by
  rw [TDFExchange.run_move]
  · simp [extractLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [extractLayout2,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def extractLayout3 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 4).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 23 22 (by decide)).seq <|
  (Move.write 1 23 (by decide))

theorem extractLayout3_weight (B : ℕ) : (extractLayout3 B).block.weight ≤ 100 := by
  simp only [extractLayout3,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem extractLayout3_run (B : ℕ) (dx j : Word)
    (h_dx : dx.length ≤ B) (h_j : j.length ≤ B) :
    (router (extractLayout3 B).block).run (encodeTuple [dx,j]) = PMF.pure (encodeTuple [encodeTuple [j,dx]]) := by
  rw [TDFExchange.run_move]
  · simp [extractLayout3,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [extractLayout3,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def extractLayout4 (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 22 3).seq <|
  (Move.write 1 22 (by decide))

theorem extractLayout4_weight (B : ℕ) : (extractLayout4 B).block.weight ≤ 100 := by
  simp only [extractLayout4,Move.seq,Move.copy,Move.read,Move.write,Route.seq,Route.copy,Route.read,Route.write]; decide

theorem extractLayout4_run (B : ℕ) (out : Word)
    (h_out : out.length ≤ B) :
    (router (extractLayout4 B).block).run (encodeTuple [out]) = PMF.pure (encodeTuple [out]) := by
  rw [TDFExchange.run_move]
  · simp [extractLayout4,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  · simp [extractLayout4,Move.seq,Move.read,Move.copy,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega


end Foundations.LinearSigma.Generic
