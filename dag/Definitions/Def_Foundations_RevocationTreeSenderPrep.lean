import Definitions.Def_Foundations_RevocationTreeBatch

/-! # Preparing the broadcast sender's cipher calls on tapes
Sample one fresh body key, then write the framed arguments to the body cipher
and the wrapping cipher in public cover order. Only public node indices enter
the control program; node keys are extracted from the packed setup input.
-/
namespace Foundations.RevocationTree.SenderPrep
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM

def arg (pw k m : Word) := encodeTuple [pw,k,m]

def emit (pw : Word) (N : ℕ) : Prog 42 :=
  putW 3 pw ⨾ frmL 7 N [3,4,5] ⨾ frmL 41 N [7]

theorem emit_lf (pw : Word) (N : ℕ) : (emit pw N).LoopFree :=
  ⟨loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩

theorem emit_cf (pw : Word) (N : ℕ) : (emit pw N).CoinFree := by
  have h1 := coinFree_putW (3 : Fin 42) pw
  have h2 := cf_frmL (7 : Fin 42) N [3,4,5]
  have h3 := cf_frmL (41 : Fin 42) N [7]
  simp only [Prog.CoinFree] at *
  simp [emit,Prog.coinFreeB, *]

theorem emit_law (pw : Word) (N : ℕ) (s : Store 42) (h7 : s 7 = [])
    (h : (arg pw (s 4) (s 5)).length ≤ N) :
    let t := run (emit pw N) s
    t 7 = [] ∧ t 10 = s 10 ∧ t 38 = s 38 ∧
      t 41 = s 41 ++ MultiTapeTM.frame (arg pw (s 4) (s 5)) := by
  simp only [emit,run_seq,run_putW]
  simp only [arg,encodeTuple_cons,encodeTuple_nil,length_frame,List.length_append,List.length_nil] at h
  rw [run_frmL_full 7 N [3,4,5] _ (by decide) (by decide) (by simp [Function.update_apply];omega)]
  rw [run_frmL_full 41 N [7] _ (by decide) (by decide) (by
    simp [clrL,Function.update_apply,h7,encodeTuple_cons,encodeTuple_nil,length_frame];omega)]
  simp [arg,clrL,Function.update_apply,h7,encodeTuple_single]

def slice (t : Word) (w i : ℕ) := (t.drop (i*w)).take w

def load (w i : ℕ) : Prog 42 :=
  .prim (.copy 6 10) ⨾ dropL 6 (i*w) ⨾ .prim (.clear 4) ⨾ mvL 4 6 w ⨾ .prim (.copy 5 38)

def slots (pw : Word) (w N : ℕ) : List ℕ → Prog 42
  | [] => nop 41
  | i :: is => load w i ⨾ emit pw N ⨾ slots pw w N is

theorem slots_flags (pw : Word) (w N : ℕ) (is : List ℕ) :
    (slots pw w N is).LoopFree ∧ (slots pw w N is).CoinFree := by
  induction is with
  | nil => exact ⟨trivial,rfl⟩
  | cons i is ih =>
    have c1 := cf_dropL (6 : Fin 42) (i*w)
    have c2 := cf_mvL (4 : Fin 42) 6 w
    have c3 := emit_cf pw N
    obtain ⟨hl,hc⟩ := ih
    simp only [Prog.CoinFree] at *
    simp [slots,load,Prog.LoopFree,Prog.coinFreeB,lf_dropL,lf_mvL,emit_lf, *]

theorem load_law (w i : ℕ) (s : Store 42) :
    let t := run (load w i) s
    t 4 = slice (s 10) w i ∧ t 5 = s 38 ∧ t 7 = s 7 ∧ t 10 = s 10 ∧
     t 38 = s 38 ∧ t 41 = s 41 := by
  simp [load,run_seq,run_prim,Prim.apply,run_dropL,run_mvL (by decide : (4 : Fin 42) ≠ 6),
    slice,Function.update_apply]

def requests (pw t k : Word) (w : ℕ) (is : List ℕ) := is.map fun i => arg pw (slice t w i) k

theorem slots_law (pw : Word) (w N : ℕ) (is : List ℕ) (s : Store 42) (h7 : s 7 = [])
    (hl : ∀ i ∈ is, (arg pw (slice (s 10) w i) (s 38)).length ≤ N) :
    run (slots pw w N is) s 41 = s 41 ++ encodeTuple (requests pw (s 10) (s 38) w is) := by
  induction is generalizing s with
  | nil => simp [slots,requests,run_nop,encodeTuple_nil]
  | cons i is ih =>
    simp only [slots,run_seq]
    obtain ⟨l4,l5,l7,l10,l38,l41⟩ := load_law w i s
    obtain ⟨e7,e10,e38,e41⟩ := emit_law pw N (run (load w i) s) (l7.trans h7)
      (by rw [l4,l5];exact hl _ (.head ..))
    rw [ih _ e7 (by rw [e10,l10,e38,l38];exact fun i hi => hl i (.tail _ hi))]
    simp [e41,l4,l5,l41,e10,l10,e38,l38,requests,encodeTuple_cons,List.append_assoc]

def core (p q : Cipher.Params) (N : ℕ) (is : List ℕ) : Prog 42 :=
  .prim (.copy 4 38) ⨾ .prim (.copy 5 11) ⨾ emit (Cipher.paramsWord q) N ⨾
    slots (Cipher.paramsWord p) p.keyLen N is

theorem core_flags (p q : Cipher.Params) (N : ℕ) (is : List ℕ) :
    (core p q N is).LoopFree ∧ (core p q N is).CoinFree := by
  obtain ⟨hl,hc⟩ := slots_flags (Cipher.paramsWord p) p.keyLen N is
  have he := emit_cf (Cipher.paramsWord q) N
  simp only [Prog.CoinFree] at *
  simp [core,Prog.LoopFree,Prog.coinFreeB,emit_lf, *]

noncomputable def machine (p q : Cipher.Params) (N : ℕ) (is : List ℕ) :=
  parseCM [10,11] q.keyLen (core p q N is) N N

def size (p q : Cipher.Params) (tapeLen msgLen : ℕ) :=
  16*((Cipher.paramsWord p).length+(Cipher.paramsWord q).length+tapeLen+msgLen+p.keyLen+q.keyLen+2)

theorem run_machine (p q : Cipher.Params) (N : ℕ) (is : List ℕ) (t m : Word)
    (hn : size p q t.length m.length ≤ N) :
    (machine p q N is).run (encodeTuple [t,m]) = (uniformWord q.keyLen).map fun k =>
      encodeTuple (arg (Cipher.paramsWord q) k m :: requests (Cipher.paramsWord p) t k p.keyLen is) := by
  unfold size at hn
  rw [machine,run_parseCM _ (by unfold Reserved;decide) _ _ (core_flags ..).1 (core_flags ..).2 N N
    [t,m] rfl (by simp;omega) (by simp [encodeTuple_cons,encodeTuple_nil,length_frame];omega)]
  apply Probability.PMF.map_congr_on_support
  intro k hk
  have hkl := BitString.length_of_mem_support_uniformList hk
  simp only [core,run_seq,run_prim,Prim.apply]
  let s : Store 42 := Function.update (Function.update (Function.update (ld [10,11] [t,m]) 38 k) 4 k) 5 m
  change run (slots (Cipher.paramsWord p) p.keyLen N is) (run (emit (Cipher.paramsWord q) N) s) 41 = _
  obtain ⟨h7,h10,h38,h41⟩ := emit_law (Cipher.paramsWord q) N s (by simp [s,ld,updApp])
    (by simp [arg,encodeTuple_cons,encodeTuple_nil,length_frame,s,ld,updApp,hkl];omega)
  rw [slots_law _ _ _ _ _ h7 (by
    intro i _
    have hs : (slice t p.keyLen i).length ≤ p.keyLen := List.length_take_le ..
    rw [h10,h38]
    simp [s,ld,updApp,arg,encodeTuple_cons,encodeTuple_nil,length_frame,hkl];omega)]
  rw [h41,h10,h38]
  simp [s,ld,updApp,encodeTuple_cons]

def costBound (p q : Cipher.Params) (N A k : ℕ) :=
  KM*(100*(N+q.keyLen+(Cipher.paramsWord q).length+1)+
    k*(100*(N+p.keyLen+(Cipher.paramsWord p).length+1)+A*p.keyLen)+20)^2

theorem slots_count (pw : Word) (w N A : ℕ) (is : List ℕ) (hi : ∀ i ∈ is, i ≤ A) :
    pcount (slots pw w N is) ≤ is.length*(100*(N+w+pw.length+1)+A*w)+1 := by
  induction is with
  | nil => simp [slots,nop,pcount]
  | cons i is ih =>
    have ih' := ih (fun j hj => hi j (.tail _ hj))
    have hmul := Nat.mul_le_mul_right w (hi i (.head ..))
    simp only [slots,load,emit,pcount,pcount_dropL,pcount_mvL,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
    rw [Nat.succ_mul is.length]; omega

theorem machine_cost (p q : Cipher.Params) (N A : ℕ) (is : List ℕ) (hi : ∀ i ∈ is, i ≤ A) :
    (machine p q N is).cost ≤ costBound p q N A is.length := by
  apply (cost_parseCM_le _ _ (core_flags ..).1 N N).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hs := slots_count (Cipher.paramsWord p) p.keyLen N A is hi
  simp only [core,emit,pcount,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
  omega

end Foundations.RevocationTree.SenderPrep
