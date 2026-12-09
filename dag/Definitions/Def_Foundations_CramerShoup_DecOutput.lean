import Definitions.Def_Foundations_CramerShoup_Fields
import Definitions.Def_Foundations_CramerShoup_Answer
import Definitions.Def_Foundations_CramerShoup_Clip

/-! # Routing authenticated decryption inputs and outputs -/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
variable (C : CramerShoup.Comp)

def decCipher : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 28 (pwC C)).seq <|
  (Move.write 31 28 (by decide)).seq <|
  (Move.copy 28 3).seq <|
  (Move.write 31 28 (by decide)).seq <|
  (Move.copy 28 4).seq <|
  (Move.write 31 28 (by decide)).seq <|
  (Move.write 1 31 (by decide)).seq <|
  (Move.copy 28 5).seq <|
  (Move.write 1 28 (by decide))

theorem decCipher_weight : (decCipher C).block.weight ≤ 1000 := by
  simp only [decCipher,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,Route.seq,Route.read,Route.write,Route.copy,Route.literal]; decide

theorem run_decCipher (key c gatebit : List Bool)
    (hl_key : key.length ≤ Sz C)
    (hl_c : c.length ≤ Sz C)
    (hl_gatebit : gatebit.length ≤ Sz C)
    : ((decCipher C).machine C).run (encodeTuple [key,c,gatebit]) = PMF.pure (encodeTuple [encodeTuple [pwC C,key,c],gatebit]) := by
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  have h_pwC : (pwC C).length ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [decCipher,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,rawV,rawW,rawC,hd_cons,length_elt]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,nn,Nb]; omega
  · simp [decCipher,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,rawV,rawW,rawC,hd_cons,length_elt,Nb] <;> omega

def decFinish : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.choose 4 (Move.copy 35 3) (Move.literal 35 [false])).seq <|
  (Move.copy 28 35).seq <|
  (Move.write 1 28 (by decide))

theorem decFinish_weight : (decFinish C).block.weight ≤ 1000 := by
  simp only [decFinish,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,Route.seq,Route.read,Route.write,Route.copy,Route.literal]; decide

theorem run_decFinish (answer gatebit : List Bool)
    (hl_answer : answer.length ≤ Sz C)
    (hl_gatebit : gatebit.length ≤ Sz C)
    : ((decFinish C).machine C).run (encodeTuple [answer,gatebit]) = PMF.pure (encodeTuple [if hd gatebit then answer else [false]]) := by
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  cases hh : hd gatebit
  all_goals
    rw [Move.run_machine]
    · simp [decFinish,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,rawV,rawW,rawC,hd_cons,length_elt, hh]
    · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,nn,Nb]; omega
    · simp [decFinish,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,rawV,rawW,rawC,hd_cons,length_elt, hh,Nb] <;> omega

end Foundations.CSM
