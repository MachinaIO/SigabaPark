import Definitions.Def_Foundations_StreamCipher_ReductionUniform
import Definitions.Def_Foundations_Merkle_ProgramBounds
import Definitions.Def_Foundations_MerkleDamgard_WrapCost

/-! # Uniform cost of the PRG stream cipher
The constant-word writer has an additive length bound in the parameter word.
This bounds the clock and description of the original preparation program,
including the unary encoding of its variable message-length set.
-/
namespace Foundations.StreamCipher.ImplU
open SigabaNeo SigabaNeo.Tape Cslib Turing MerkleDamgard.MDL MerkleDamgard.MDQ MerkleBounds
structure Param where
  s : ℕ
  t : ℕ
  k : ℕ
  l : ℕ
def z (p : Param) := p.s+p.t+p.k+p.l

theorem writer {k : ℕ} (o : Fin k) : ∀ (w : List Bool) (M : ℕ),
    Kit.XUBP (snocW o w) M ((w.length+1)*(2*(M+w.length+1)+3)) (M+w.length+1)
  | [],M => (xubp_prim (.copy o o) M).mono (by simp) (by simp)
  | b::w,M => by
    apply ((xubp_prim (.snoc o b) M).seq (writer o w (M+1))).mono <;> simp <;> nlinarith

theorem writerP {k : ℕ} (o : Fin k) (w : List Bool) :
    P2 (snocW o w) ((w.length+1)*(2*w.length+5)) (w.length+2) := by
  intro M
  apply (writer o w M).mono
  · rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    calc _ ≤ (2*w.length+5)*(M+1) := by nlinarith
         _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  · nlinarith

theorem writerS {k : ℕ} (o : Fin k) : ∀ w, (snocW o w).size ≤ 60*(w.length+1)
  | [] => ReductionUniform.size_prim_le _
  | b::w => by
    have h := writerS o w
    have t := ReductionUniform.size_prim_le (Prim.snoc o b)
    change (Prog.prim (.snoc o b)).size + (snocW o w).size ≤ _
    simp only [List.length_cons]; omega

def w (p : Param) := MultiTapeTM.frame (prgPw p.t p.k p.l)
theorem sw : Poly z (fun p => (w p).length) := by
  refine ⟨12,1,fun p => ?_⟩
  simp [w,prgPw,PRG.paramsWord,prgParams,ReductionUniform.len_three,unary,Prog.length_frame,z]; omega

theorem prepC : Poly z (fun p => (prepM p.s p.t p.k p.l).cost) := by
  obtain ⟨A,B,h⟩ := p2_frameApP (6 : Fin 9) 2 8 4
  obtain ⟨C,D,j⟩ := p2_frameApP (7 : Fin 9) 6 8 4
  obtain ⟨E,F,v⟩ := p2_frameApP (7 : Fin 9) 3 8 4
  let tail := h.seq (j.seq v)
  have cert p := (P2.frame pA p2_unfrP (by decide)).seq ((P2.frame pK p2_unfrP (by decide)).seq
    ((P2.frame pM p2_unfrP (by decide)).seq ((writerP (6 : Fin 9) (w p)).seq tail)))
  have hn : Poly z (fun p => prepBound p.s p.k p.l + 1) := by
    refine ⟨20,2,fun p => ?_⟩
    have hh := ReductionUniform.length_cipherPw_le p.s p.k p.l
    have e : (p.s+p.k+p.l+1)^2 ≤ (z p+1)^2 := Nat.pow_le_pow_left (by unfold z; omega) _
    have h1 : z p+1 ≤ (z p+1)^2 := by nlinarith
    dsimp [prepBound,cipherPw,z] at *; omega
  let prog (p : Param) := prepProg (prgPw p.t p.k p.l)
  have hs : Poly z (fun p => (prog p).size) := by
    have hsum := ((const 60).mul (sw.add (const 1))).of_le (fun p => writerS (6 : Fin 9) (w p))
    unfold prog prepProg
    simp only [XProg.size]
    repeat' first | with_reducible apply const | exact hsum | with_reducible apply Poly.add
  have hst : Poly z (fun p => ((prog p).toMachineT 0 7 0).states) := by
    simpa only [XProg.states_toMachineT,XProg.card_state] using hs.add (const 4)
  have hd : Poly z (fun p => ((prog p).toMachineT 0 7 0).descLen) := by
    apply ((((const 6).mul hst).mul (const (3^9))).mul ((const 80).add hst)).of_le
    intro p
    have hh := MLoop.size_le_self ((prog p).toMachineT 0 7 0).states
    simp only [Machine.descLen,Machine.entryBits,tapes_toMachineT,pow_zero,Nat.mul_one,Nat.size_zero]
    gcongr <;> omega
  have time p := time_toMachineT_le (cert p) 0 7 (prepBound p.s p.k p.l)
  apply Poly.of_le _ (fun p => Nat.add_le_add (time p) (descLen_toMachineT (prog p) 0 7 _).le)
  repeat' first | with_reducible apply const | with_reducible exact sw | with_reducible exact hn | with_reducible exact hd | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem streamC_poly : Poly z (fun p => streamC p.s p.t p.k p.l) := by
  obtain ⟨A,B,h⟩ := p2_frameApP (6 : Fin 8) 3 7 4
  have hp : P2 postProg _ _ := (P2.frame qW p2_unfrP (by decide)).seq
    ((P2.frame qR p2_unfrP (by decide)).seq ((P2.frame qM p2_unfrP (by decide)).seq ((p2_prim _).seq h)))
  have ht : Poly z (fun p => (StreamCipher.postM p.l).cost) := by
    have hn : Poly z (fun p => postBound p.l+1) := ⟨10,1,fun p => by unfold z postBound; simp; omega⟩
    apply (((const _).mul (hn.pow 2)).add (const (postProg.toMachineT 0 6 0).descLen)).of_le
    intro p
    exact Nat.add_le_add (time_toMachineT_le hp 0 6 _) (descLen_toMachineT ..).le
  have hb : Poly z (fun p => carryBound p.t p.k p.l) := by
    refine ⟨40,1,fun p => ?_⟩
    simp [carryBound,prgPw,PRG.paramsWord,prgParams,ReductionUniform.len_three,unary,z]; omega
  unfold streamC Carry.carryFactor Carry.onFirstFactor
  repeat' first | with_reducible apply const | with_reducible exact prepC | with_reducible exact ht | with_reducible exact hb | with_reducible apply Poly.add | with_reducible apply Poly.mul

end Foundations.StreamCipher.ImplU
