import Definitions.Def_Foundations_CramerShoup_Select
import Definitions.Def_Foundations_CramerShoup_Fields
import Definitions.Def_Foundations_CramerShoup_Answer
import Definitions.Def_Foundations_CramerShoup_Clip

/-! # Parsing and routing decryption inputs -/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
variable (C : CramerShoup.Comp)

def decStart : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 11 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 12 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 23 12).seq <|
  (Move.softRead 24 23 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 25 23 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 26 23 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 27 23 (by decide) (by decide) (by decide)).seq <|
  (Move.takeWord 29 27 (by decide) C.ctLen (by unfold Nb Sz; omega)).seq <|
  (Move.copy 28 24).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 25).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 5).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 6).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 7).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 8).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 9).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 10).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 11).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 29).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 12).seq <|
  (Move.write 1 28 (by decide))

theorem decStart_weight : (decStart C).block.weight ≤ 1000 := by
  simp only [decStart,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,Route.seq,Route.read,Route.write,Route.copy,Route.literal]; decide

theorem run_decStart (s a b a1 b1 a2 b2 ct : List Bool)
    (hl_s : s.length ≤ Sz C)
    (hl_a : a.length ≤ Sz C)
    (hl_b : b.length ≤ Sz C)
    (hl_a1 : a1.length ≤ Sz C)
    (hl_b1 : b1.length ≤ Sz C)
    (hl_a2 : a2.length ≤ Sz C)
    (hl_b2 : b2.length ≤ Sz C)
    (hl_ct : ct.length ≤ 16*Sz C)
    : ((decStart C).machine C).run (encodeTuple [pwE C,encodeTuple [s,a,b,a1,b1,a2,b2],ct]) = PMF.pure (encodeTuple [rawV C ct,rawW C ct,s,a,b,a1,b1,a2,b2,rawC C ct,ct]) := by
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  have h_pwE : (pwE C).length ≤ Sz C := by unfold Sz; omega
  obtain ⟨hv,hw,hc⟩ := raw_lengths C ct
  simp only [rawV,rawW,rawC,Nb] at hv hw hc
  have hct : C.ctLen ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [decStart,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,rawV,rawW,rawC,hd_cons,length_elt]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,nn,Nb]; omega
  · simp [decStart,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,rawV,rawW,rawC,hd_cons,length_elt,Nb] <;> omega

def decSwap : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 11 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 12 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 13 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 28 4).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 3).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 5).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 6).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 7).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 8).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 9).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 10).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 11).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 12).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 13).seq <|
  (Move.write 1 28 (by decide))

theorem decSwap_weight : (decSwap C).block.weight ≤ 1000 := by
  simp only [decSwap,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,Route.seq,Route.read,Route.write,Route.copy,Route.literal]; decide

theorem run_decSwap (v rawW s a b a1 b1 a2 b2 c ct : List Bool)
    (hl_v : v.length ≤ Sz C)
    (hl_rawW : rawW.length ≤ 16*Sz C)
    (hl_s : s.length ≤ Sz C)
    (hl_a : a.length ≤ Sz C)
    (hl_b : b.length ≤ Sz C)
    (hl_a1 : a1.length ≤ Sz C)
    (hl_b1 : b1.length ≤ Sz C)
    (hl_a2 : a2.length ≤ Sz C)
    (hl_b2 : b2.length ≤ Sz C)
    (hl_c : c.length ≤ Sz C)
    (hl_ct : ct.length ≤ 16*Sz C)
    : ((decSwap C).machine C).run (encodeTuple [v,rawW,s,a,b,a1,b1,a2,b2,c,ct]) = PMF.pure (encodeTuple [rawW,v,s,a,b,a1,b1,a2,b2,c,ct]) := by
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [decSwap,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,hd_cons,length_elt]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,nn,Nb]; omega
  · simp [decSwap,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,hd_cons,length_elt,Nb] <;> omega

def decHash : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 11 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 12 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 13 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 28 (pwH C)).seq <|
  (Move.write 31 28 (by decide)).seq <|
  (Move.copy 28 5).seq <|
  (Move.write 31 28 (by decide)).seq <|
  (Move.copy 28 4).seq <|
  (Move.write 32 28 (by decide)).seq <|
  (Move.copy 28 3).seq <|
  (Move.write 32 28 (by decide)).seq <|
  (Move.write 31 32 (by decide)).seq <|
  (Move.write 1 31 (by decide)).seq <|
  (Move.copy 28 4).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 3).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 6).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 7).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 8).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 9).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 10).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 11).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 12).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 13).seq <|
  (Move.write 1 28 (by decide))

theorem decHash_weight : (decHash C).block.weight ≤ 1000 := by
  simp only [decHash,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,Route.seq,Route.read,Route.write,Route.copy,Route.literal]; decide

theorem run_decHash (w v s a b a1 b1 a2 b2 c ct : List Bool)
    (hl_w : w.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_s : s.length ≤ Sz C)
    (hl_a : a.length ≤ Sz C)
    (hl_b : b.length ≤ Sz C)
    (hl_a1 : a1.length ≤ Sz C)
    (hl_b1 : b1.length ≤ Sz C)
    (hl_a2 : a2.length ≤ Sz C)
    (hl_b2 : b2.length ≤ Sz C)
    (hl_c : c.length ≤ Sz C)
    (hl_ct : ct.length ≤ 16*Sz C)
    : ((decHash C).machine C).run (encodeTuple [w,v,s,a,b,a1,b1,a2,b2,c,ct]) = PMF.pure (encodeTuple [encodeTuple [pwH C,s,encodeTuple [v,w]],v,w,a,b,a1,b1,a2,b2,c,ct]) := by
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  have h_pwH : (pwH C).length ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [decHash,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,rawV,rawW,rawC,hd_cons,length_elt]
  · simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,nn,Nb]; omega
  · simp [decHash,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,inputStore,Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,rawV,rawW,rawC,hd_cons,length_elt,Nb] <;> omega

def decCheck : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 11 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 12 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 13 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 14 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 15 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 16 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 17 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 18 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 19 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 20 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 21 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 22 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 28 13).seq <|
  (Move.write 30 28 (by decide)).seq <|
  (Move.copy 28 14).seq <|
  (Move.write 30 28 (by decide)).seq <|
  (Move.copy 28 3).seq <|
  (Move.write 30 28 (by decide)).seq <|
  (Move.copy 28 21).seq <|
  (Move.write 30 28 (by decide)).seq <|
  (Move.copy 28 11).seq <|
  (Move.write 36 28 (by decide)).seq <|
  (Move.copy 28 10).seq <|
  (Move.write 36 28 (by decide)).seq <|
  (Move.copy 28 22).seq <|
  (Move.write 36 28 (by decide)).seq <|
  (Move.literal 28 (C.P.elt 0)).seq <|
  (Move.write 37 28 (by decide)).seq <|
  (Move.literal 28 (C.P.elt 0)).seq <|
  (Move.write 37 28 (by decide)).seq <|
  (Move.copy 28 30).seq <|
  (Move.write 37 28 (by decide)).seq <|
  (Move.equal 36 37 35).seq <|
  (Move.literal 28 (pwK C)).seq <|
  (Move.write 31 28 (by decide)).seq <|
  (Move.copy 28 13).seq <|
  (Move.write 31 28 (by decide)).seq <|
  (Move.copy 28 8).seq <|
  (Move.write 31 28 (by decide)).seq <|
  (Move.write 1 31 (by decide)).seq <|
  (Move.copy 28 21).seq <|
  (Move.write 1 28 (by decide)).seq <|
  (Move.copy 28 35).seq <|
  (Move.write 1 28 (by decide))

theorem decCheck_weight : (decCheck C).block.weight ≤ 1000 := by
  simp only [decCheck,Move.seq,Move.read,Move.write,Move.copy,Move.softRead,Move.takeWord,Move.literal,Move.equal,Move.choose,Route.seq,Route.read,Route.write,Route.copy,Route.literal]; decide

set_option maxHeartbeats 18000000 in
theorem run_decCheck (tag h2 v2 h1 v1 z v0 wq vq dig v w a b a1 b1 a2 b2 c ct : List Bool)
    (hl_tag : tag.length ≤ Sz C)
    (hl_h2 : h2.length ≤ Sz C)
    (hl_v2 : v2.length ≤ Sz C)
    (hl_h1 : h1.length ≤ Sz C)
    (hl_v1 : v1.length ≤ Sz C)
    (hl_z : z.length ≤ Sz C)
    (hl_v0 : v0.length ≤ Sz C)
    (hl_wq : wq.length ≤ Sz C)
    (hl_vq : vq.length ≤ Sz C)
    (hl_dig : dig.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_w : w.length ≤ Sz C)
    (hl_a : a.length ≤ Sz C)
    (hl_b : b.length ≤ Sz C)
    (hl_a1 : a1.length ≤ Sz C)
    (hl_b1 : b1.length ≤ Sz C)
    (hl_a2 : a2.length ≤ Sz C)
    (hl_b2 : b2.length ≤ Sz C)
    (hl_c : c.length ≤ Sz C)
    (hl_ct : ct.length ≤ 16*Sz C)
    : ((decCheck C).machine C).run (encodeTuple [tag,h2,v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) = PMF.pure (encodeTuple [encodeTuple [pwK C,v,z],c,[decide (vq = C.P.elt 0 ∧ wq = C.P.elt 0 ∧ ct = encodeTuple [v,w,tag,c])]]) := by
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  have hg := width_le_Sz C
  have h_pwK : (pwK C).length ≤ Sz C := by unfold Sz; omega
  have eqCheck : (encodeTuple [vq,wq,ct] = encodeTuple [C.P.elt 0,C.P.elt 0,encodeTuple [v,w,tag,c]]) ↔
      vq = C.P.elt 0 ∧ wq = C.P.elt 0 ∧ ct = encodeTuple [v,w,tag,c] := by simp [encodeTuple_injective.eq_iff]
  simp only [Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_nil,List.append_assoc] at eqCheck
  rw [Move.run_machine]
  · simp [decCheck,Move.seq,Move.read,Move.write,Move.copy,Move.literal,Move.equal,inputStore,
      Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,eqCheck]
  · apply fits_input C _ (by simp)
    intro x hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · simp [decCheck,Move.seq,Move.read,Move.write,Move.copy,Move.literal,Move.equal,inputStore,
      Prog.encodeTuple_cons,Prog.encodeTuple_nil,peel_frame,peel_single,List.append_assoc,length_elt,Nb] <;> omega

end Foundations.CSM
