import Definitions.Def_Foundations_Yao_RowMachine
import Definitions.Def_Foundations_Yao_Select

/-! Wire addressing on the serialized Yao token bank. Each record has the same
bit width. An out-of-range gate reference reads wire zero as required by rd. -/

namespace Foundations.Yao.WireRoute

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM

/-- Tape 9 holds the unary index. Tape 10 is a copy of the bank. -/
def step (stride : ℕ) : Prog 42 :=
  .ifBlank 9 (Prog.nop 10) (.prim (.tail 9) ⨾ dropL 10 stride)

def seek (stride cap : ℕ) := rep 10 (step stride) cap

private theorem run_seek_zero (d m : ℕ) (s : Store 42) (hs : s 9 = []) :
    run (seek d m) s = s := by
  induction m with
  | zero => simp [seek,rep,run_nop]
  | succ m ih =>
    change run (step d ⨾ seek d m) s = s
    simp [step,run_seq,run_ifBlank,hs,run_nop,ih]

theorem run_seek (d m i : ℕ) (s : Store 42) (hi : i ≤ m) (hs : s 9 = unary i) :
    run (seek d m) s = Function.update (Function.update s 9 []) 10 ((s 10).drop (i*d)) := by
  induction m generalizing i s with
  | zero =>
    obtain rfl : i = 0 := by omega
    have he : s 9 = [] := hs
    rw [run_seek_zero _ _ _ he]
    simp [← he,Function.update_eq_self]
  | succ m ih =>
    cases i with
    | zero =>
      have he : s 9 = [] := hs
      rw [run_seek_zero _ _ _ he]
      simp [← he,Function.update_eq_self]
    | succ i =>
      have h : s 9 ≠ [] := by simp [hs,unary,List.replicate_succ]
      change run (step d ⨾ seek d m) s = _
      simp only [step,run_seq,run_ifBlank,if_neg h,run_prim,Prim.apply,run_dropL]
      rw [ih i _ (by omega) (by simp [hs,unary,List.replicate_succ])]
      funext t
      by_cases h₉ : t = 9
      · subst t; simp
      by_cases h₁₀ : t = 10
      · subst t; simp [List.drop_drop,Nat.succ_mul,Nat.add_comm]
      · simp [h₉,h₁₀]

/-- Skipping fixed-width frames preserves the canonical encoding of the suffix. -/
theorem drop_bank (n i : ℕ) (ws : List (List Bool)) (hw : ∀ w ∈ ws, w.length = n) :
    (encodeTuple ws).drop (i*(2*n+1)) = encodeTuple (ws.drop i) := by
  induction i generalizing ws with
  | zero => simp
  | succ i ih =>
    cases ws with
    | nil => simp [Prog.encodeTuple_nil]
    | cons w ws =>
      have hlen : (frame w).length = 2*n+1 := by rw [MultiTapeTM.length_frame, hw w (by simp)]
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, Prog.encodeTuple_cons, ← hlen,
        List.drop_left,hlen, ih ws (fun v hv => hw v (by simp [hv]))]
      rfl

/-- The bank on tape 8 and the unary address on tape 6 are preserved. The selected
word is appended to tape 7, and both work tapes return blank. -/
def wire (n cap : ℕ) : Prog 42 :=
  .prim (.copy 9 6) ⨾ .prim (.copy 10 8) ⨾ seek (2*n+1) cap ⨾
  .ifBlank 10 (.prim (.copy 10 8)) (Prog.nop 10) ⨾ DHM.unframeN 7 10 n ⨾ .prim (.clear 10)

def atWire (ws : List (List Bool)) (i : ℕ) : List Bool :=
  ws.getD (if i < ws.length then i else 0) []

private theorem front (ws : List (List Bool)) (i : ℕ) (hne : ws ≠ []) :
    ∃ rest, (if encodeTuple (ws.drop i) = [] then encodeTuple ws else encodeTuple (ws.drop i)) =
      frame (atWire ws i) ++ rest ∧ atWire ws i ∈ ws := by
  by_cases hi : i < ws.length
  · cases hd : ws.drop i with
    | nil => simp [List.drop_eq_nil_iff] at hd; omega
    | cons v vs =>
      have hv : ws[i] = v := by simpa [List.head?_drop, List.getElem?_eq_getElem hi] using congrArg List.head? hd
      have hn : encodeTuple (v::vs) ≠ [] := by simp [Prog.encodeTuple_cons]
      refine ⟨encodeTuple vs, ?_, ?_⟩
      · simp [hd,hn,atWire,hi,List.getD_eq_getElem _ _ hi,hv,Prog.encodeTuple_cons]
      · simp [atWire,hi,List.getD_eq_getElem _ _ hi]
  · have hd := List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt hi)
    cases ws with
    | nil => contradiction
    | cons v vs =>
      have hat : atWire (v::vs) i = v := by rw [atWire,if_neg hi]; rfl
      refine ⟨encodeTuple vs,?_,?_⟩ <;>
        simp [hd,Prog.encodeTuple_nil,Prog.encodeTuple_cons,hat]

theorem run_wire (n cap i : ℕ) (ws : List (List Bool)) (s : Store 42) (hi : i ≤ cap)
    (hw : ∀ w ∈ ws, w.length = n) (hne : ws ≠ [])
    (hb : s 8 = encodeTuple ws) (ha : s 6 = unary i) (h9 : s 9 = []) (h10 : s 10 = []) :
    run (wire n cap) s = Function.update s 7 (s 7 ++ atWire ws i) := by
  obtain ⟨rest,hr,hm⟩ := front ws i hne
  have hlen := hw _ hm
  let x := encodeTuple (ws.drop i)
  let t := Function.update s (10 : Fin 42) x
  have hseek := run_seek (2*n+1) cap i (Function.update (Function.update s (9 : Fin 42) (s 6)) 10 (s 8)) hi
    (by simp [ha])
  have ht : run (seek (2*n+1) cap) (Function.update (Function.update s 9 (s 6)) 10 (s 8)) = t := by
    rw [hseek]
    funext q
    by_cases h : q = 10
    · subst q; simp [t,x,hb,drop_bank _ _ _ hw]
    by_cases h' : q = 9
    · subst q; simp [t,h9]
    · simp [t,h,h']
  let u := if x = [] then Function.update t (10 : Fin 42) (s 8) else t
  have hchoose : run (.ifBlank 10 (.prim (.copy 10 8)) (Prog.nop 10)) t = u := by
    simp [run_ifBlank,run_nop,run_prim,Prim.apply,u,t]
  have hu : u 10 = frame (atWire ws i) ++ rest := by
    by_cases h : x = [] <;> simpa [u,t,h,x,hb] using hr
  have hu7 : u 7 = s 7 := by by_cases h : x = [] <;> simp [u,t,h]
  simp only [wire,run_seq,run_prim,Prim.apply,ht,hchoose]
  simp only [Function.update_of_ne (by decide : (8 : Fin 42) ≠ 9),ht,hchoose]
  have hun := DHM.run_unframeN (o := (7 : Fin 42)) (by decide) _ _ _ hu
  rw [hlen] at hun
  rw [hun]
  funext q
  by_cases h : q = 10
  · subst q; simp [h10]
  by_cases h' : q = 7
  · subst q; simp [hu7]
  · by_cases hx : x = [] <;> simp [h,h',u,t,hx]

theorem lf_wire (n cap : ℕ) : (wire n cap).LoopFree :=
  ⟨trivial,trivial,lf_rep _ (P := step _) ⟨trivial,trivial,lf_dropL ..⟩ _,
    ⟨trivial,trivial⟩,DHM.lf_unframeN ..,trivial⟩

theorem cf_wire (n cap : ℕ) : (wire n cap).CoinFree := by
  have hs : (step (2*n+1)).CoinFree := by
    have h := cf_dropL (10 : Fin 42) (2*n+1)
    simpa [step,Prog.CoinFree,Prog.coinFreeB,Prog.nop] using h
  have hr := cf_rep 10 hs cap
  have hu := DHM.cf_unframeN (7 : Fin 42) 10 n
  simp only [Prog.CoinFree] at hr hu ⊢
  simp [wire,seek,Prog.coinFreeB,Prog.nop,hr,hu]

theorem count_wire (n cap : ℕ) : pcount (wire n cap) = cap*(2*n+5)+3*n+8 := by
  simp [wire,seek,step,pcount,pcount_rep,pcount_dropL,DHM.pcount_unframeN,Prog.nop]
  ring

end Foundations.Yao.WireRoute
