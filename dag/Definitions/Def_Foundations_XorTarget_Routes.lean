import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! # Routing the XOR-key target-collision reduction (Boneh–Shoup Theorem 8.12) -/
namespace Foundations.XorTarget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Foundations.CSM Foundations.TDFExchange
abbrev Word := List Bool

def targetArgs (b : ℕ) (m : Word) : Move (cap b) :=
  (Move.literal 3 m).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 0 (by decide)).seq <|
  (Move.write 1 3 (by decide))

theorem targetArgs_weight (b : ℕ) (m : Word) : (targetArgs b m).block.weight ≤ 100 := by change 16 ≤ 100; decide

theorem targetArgs_run (b : ℕ) (x m : Word) (hx : x.length ≤ b) (hm : m.length ≤ b) :
    (router (targetArgs b m).block).run x = PMF.pure (encodeTuple [[],x,m]) := by
  rw [run_move]
  · simp [targetArgs,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap] <;> omega
  · simp [targetArgs,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def duplicate (b : ℕ)  : Move (cap b) :=
  (Move.copy 3 0).seq <|
  (Move.write 1 0 (by decide)).seq <|
  (Move.write 1 3 (by decide))

theorem duplicate_weight (b : ℕ)  : (duplicate b).block.weight ≤ 100 := by change 11 ≤ 100; decide

theorem duplicate_run (b : ℕ) (k : Word) (hk : k.length ≤ b) :
    (router (duplicate b).block).run k = PMF.pure (encodeTuple [k,k]) := by
  rw [run_move]
  · simp [duplicate,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap] <;> omega
  · simp [duplicate,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def xorArgs (b : ℕ)  : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 4 (by decide))

theorem xorArgs_weight (b : ℕ)  : (xorArgs b).block.weight ≤ 100 := by change 31 ≤ 100; decide

theorem xorArgs_run (b : ℕ) (v k : Word) (hv : v.length ≤ b) (hk : k.length ≤ b) :
    (router (xorArgs b).block).run (encodeTuple [v,k]) = PMF.pure (encodeTuple [[],v,k]) := by
  rw [run_move]
  · simp [xorArgs,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap] <;> omega
  · simp [xorArgs,Move.seq,Move.literal,Move.copy,Move.read,Move.write,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

end Foundations.XorTarget
