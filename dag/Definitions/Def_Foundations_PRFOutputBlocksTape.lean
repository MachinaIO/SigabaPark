import Definitions.Def_Foundations_PRFOutputBlocksOracle
import Definitions.Def_Foundations_RevocationTreeSenderPrep

/-! # Tape programs for packing PRF calls and concatenating their outputs
Boneh–Shoup Theorem 4.8. Preparation writes one framed PRF argument tuple
per public input. The seed stays on tape 10. Finalization consumes one
framed reply per input and emits one framed concatenation. -/
namespace Foundations.PRFOutputBlocks.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
open RevocationTree.SenderPrep (arg emit emit_lf emit_cf emit_law)

def packs (pw : Word) (N : ℕ) : List Word → Prog 42
  | [] => nop 41
  | x::xs => .prim (.copy 4 10) ⨾ putW 5 x ⨾ emit pw N ⨾ packs pw N xs

theorem pack_flags (pw : Word) (N : ℕ) (xs : List Word) : (packs pw N xs).LoopFree ∧ (packs pw N xs).CoinFree := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons x xs ih =>
    obtain ⟨hl,hc⟩ := ih
    have a := coinFree_putW (5:Fin 42) x
    have b := emit_cf pw N
    simp only [Prog.CoinFree] at *
    simp [packs,Prog.LoopFree,Prog.coinFreeB,loopFree_putW,emit_lf, *]

theorem pack_law (pw : Word) (N : ℕ) (xs : List Word) (s : Store 42) (hs : s 7 = [])
    (hw : ∀ x ∈ xs, (arg pw (s 10) x).length ≤ N) :
    run (packs pw N xs) s 41 = s 41 ++ encodeTuple (xs.map (arg pw (s 10))) := by
  induction xs generalizing s with
  | nil => simp [packs,run_nop,encodeTuple_nil]
  | cons x xs ih =>
    let v := Function.update (Function.update s 4 (s 10)) 5 x
    have h := emit_law pw N v (by simpa [v] using hs) (by simpa [v] using hw x (.head ..))
    obtain ⟨h7,h10,_,h41⟩ := h
    simp only [packs,run_seq,run_putW,run_prim] at ⊢
    change run (packs pw N xs) (run (emit pw N) v) 41 = _
    rw [ih _ h7 (by rw [h10];exact fun y hy => hw y (.tail _ hy)),h41,h10]
    simp [v,encodeTuple_cons,List.append_assoc]

noncomputable def prep (pw : Word) (N : ℕ) (xs : List Word) :=
  parseM [9,10] (packs pw N xs) N N

theorem run_prep (pw pp seed : Word) (N : ℕ) (xs : List Word)
    (hin : (encodeTuple [pp,seed]).length ≤ N)
    (hw : ∀ x ∈ xs, (arg pw seed x).length ≤ N) :
    (prep pw N xs).run (encodeTuple [pp,seed]) = PMF.pure (encodeTuple (xs.map (arg pw seed))) := by
  have hh := hin
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at hh
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (pack_flags ..).1 (pack_flags ..).2 _ _
    [pp,seed] rfl (by simp;omega) hin,pack_law _ _ _ _ (by simp [ld,updApp])
    (by simpa [ld,updApp] using hw)]
  simp [ld,updApp]

def flattenP (B : ℕ) : ℕ → Prog 42
  | 0 => nop 2
  | j+1 => rdN 1 0 39 (B+1) ⨾ mvL 2 1 B ⨾ flattenP B j

theorem flat_flags (B n : ℕ) : (flattenP B n).LoopFree ∧ (flattenP B n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    obtain ⟨hl,hc⟩ := ih
    have a := cf_rdN (1:Fin 42) 0 39 (B+1)
    have b := cf_mvL (2:Fin 42) 1 B
    simp only [Prog.CoinFree] at *
    simp [flattenP,Prog.LoopFree,Prog.coinFreeB,lf_rdN,lf_mvL, *]

theorem flat_law (B : ℕ) (ys : List Word) (s : Store 42) (hs : s 0 = encodeTuple ys)
    (h1 : s 1 = []) (h39 : s 39 = []) (hy : ∀ y ∈ ys, y.length ≤ B) :
    let v := run (flattenP B ys.length) s
    v 2 = s 2 ++ ys.flatten ∧ v 41 = s 41 := by
  induction ys generalizing s with
  | nil => simp [flattenP,run_nop]
  | cons y ys ih =>
    have hl := hy y (.head ..)
    simp only [List.length_cons,flattenP,run_seq,run_rdN (by decide : (1:Fin 42) ≠ 0) (by decide)
      (by decide) y (encodeTuple ys) (B+1) s (by simpa only [encodeTuple_cons] using hs) h39 (by omega),
      run_mvL (by decide : (2:Fin 42) ≠ 1)]
    let v := Function.update (Function.update (Function.update (Function.update s 1 y) 0
      (encodeTuple ys)) 2 (s 2 ++ y)) 1 []
    simp only [Function.update_self, Function.update_of_ne (by decide : (1:Fin 42) ≠ 0),
      Function.update_of_ne (by decide : (2:Fin 42) ≠ 0),Function.update_of_ne (by decide : (2:Fin 42) ≠ 1),
      h1,List.nil_append,List.take_of_length_le hl,List.drop_eq_nil_of_le hl]
    change (run (flattenP B ys.length) v 2 = _) ∧ run (flattenP B ys.length) v 41 = _
    obtain ⟨a,b⟩ := ih v (by simp [v]) (by simp [v]) (by simpa [v] using h39) (fun z hz => hy z (.tail _ hz))
    simp [a,b,v,List.append_assoc]

def finishP (B n : ℕ) : Prog 42 := flattenP B n ⨾ frmL 41 (n*B) [2]
noncomputable def finish (B n : ℕ) := pM (finishP B n) (n*(2*B+1))

theorem finish_flags (B n : ℕ) : (finishP B n).LoopFree ∧ (finishP B n).CoinFree := by
  obtain ⟨hl,hc⟩ := flat_flags B n
  have he := cf_frmL (41:Fin 42) (n*B) [2]
  simp only [Prog.CoinFree] at *
  simp [finishP,Prog.LoopFree,Prog.coinFreeB,lf_frmL, *]

theorem flat_length (ys : List Word) (B : ℕ) (hy : ∀ y ∈ ys, y.length ≤ B) :
    ys.flatten.length ≤ ys.length*B := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have := ih (fun z hz => hy z (.tail _ hz))
    have := hy y (.head ..)
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem finish_run (B : ℕ) (ys : List Word) (hy : ∀ y ∈ ys,y.length ≤ B) :
    (finish B ys.length).run (encodeTuple ys) = PMF.pure (encodeTuple [ys.flatten]) := by
  rw [finish,run_pM _ (finish_flags ..).1 (finish_flags ..).2 _ _ (Glue.length_encodeTuple_le _ _ hy),
    finishP,run_seq]
  obtain ⟨a,b⟩ := flat_law B ys (inputStore 0 (encodeTuple ys)) (by simp [inputStore])
    (by simp [inputStore]) (by simp [inputStore]) hy
  change _ = [] ++ ys.flatten at a
  rw [List.nil_append] at a
  change _ = [] at b
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by simpa [a] using flat_length ys B hy)]
  simp [a,b]

theorem count_pack (pw : Word) (N n : ℕ) (xs : List Word) (hx : ∀ x ∈ xs, x.length ≤ n) :
    pcount (packs pw N xs) ≤ xs.length*(22*N+n+pw.length+16)+1 := by
  induction xs with
  | nil => simp [packs,nop,pcount]
  | cons x xs ih =>
    have := ih (fun y hy => hx y (.tail _ hy))
    have := hx x (.head ..)
    simp only [packs,emit,pcount,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
    rw [Nat.succ_mul xs.length];omega

theorem prep_cost (pw : Word) (N n : ℕ) (xs : List Word) (hx : ∀ x ∈ xs, x.length ≤ n) :
    (prep pw N xs).cost ≤ KM*(20*N+xs.length*(22*N+n+pw.length+16)+10)^2 := by
  apply (cost_parseM_le _ (pack_flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := count_pack pw N n xs hx
  simp only [List.length_cons,List.length_nil];omega

theorem count_flat (B n : ℕ) : pcount (flattenP B n) ≤ n*(10*B+11)+1 := by
  induction n with
  | zero => simp [flattenP,nop,pcount]
  | succ n ih =>
    simp only [flattenP,pcount,pcount_rdN,pcount_mvL]
    rw [Nat.succ_mul n];omega

theorem finish_cost (B n : ℕ) : (finish B n).cost ≤ KM*(n*(20*B+12)+6)^2 := by
  apply (cost_pM_le _ (finish_flags ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hh := count_flat B n
  simp only [finishP,pcount,pcount_frmL,List.length_cons,List.length_nil]
  nlinarith

end Foundations.PRFOutputBlocks.Tape
