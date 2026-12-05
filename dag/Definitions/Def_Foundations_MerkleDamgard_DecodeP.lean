import Definitions.Def_Foundations_Merkle_WrapperP
import Definitions.Def_Foundations_StreamCipher_Handler
import Definitions.Def_Foundations_MerkleDamgard_QPost

/-!
# A polynomial decoding and padding machine for Merkle–Damgård
Read two candidate frames, guard both lengths, re-encode the candidates and
compare with the *entire* original word before padding. In particular, missing
terminators, incomplete bit pairs and trailing data receive the rejection result.
-/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Foundations.MerkleDamgard.MDP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GGMHM GlueP ElGamalM MDQ

def appendWord (i : Fin 42) : List Bool → Prog 42
  | [] => Prog.nop i
  | b::w => .prim (.snoc i b) ⨾ appendWord i w

theorem run_appendWord (i : Fin 42) (w : List Bool) (s : Store 42) :
    run (appendWord i w) s = Function.update s i (s i ++ w) := by
  induction w generalizing s with
  | nil => simp [appendWord,run_nop,Function.update_eq_self]
  | cons b w ih => simp [appendWord,run_seq,run_prim,Prim.apply,ih]

theorem lf_appendWord (i : Fin 42) (w : List Bool) : (appendWord i w).LoopFree := by
  induction w with
  | nil => trivial
  | cons b w ih => exact ⟨trivial,ih⟩

theorem cf_appendWord (i : Fin 42) (w : List Bool) : (appendWord i w).CoinFree := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [appendWord,Prog.CoinFree,Prog.coinFreeB] using ih

theorem pc_appendWord (i : Fin 42) (w : List Bool) : pcount (appendWord i w) = w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [appendWord,pcount,ih]; omega

/-- The j-th branch writes the padding suffix for a message of length j. -/
def padCh (q : Params) (i : Fin 42) : ℕ → ℕ → Prog 42
  | _,0 => Prog.nop i
  | j,r+1 => .ifBlank 15 (appendWord i (padBlock q j)) (.prim (.tail 15) ⨾ padCh q i (j+1) r)

def padAt (q : Params) (i : Fin 42) := .prim (.copy 15 i) ⨾ padCh q i 0 (q.maxLen+1)

theorem run_padCh (q : Params) {i : Fin 42} (hi : i ≠ 15) (r j : ℕ) (s : Store 42)
    (h : (s 15).length < r) :
    run (padCh q i j r) s = Function.update (Function.update s 15 []) i
      (s i ++ padBlock q (j+(s 15).length)) := by
  induction r generalizing j s with
  | zero => omega
  | succ r ih =>
    rw [padCh,run_ifBlank]
    rcases e : s 15 with _ | ⟨b,u⟩
    · simp [run_appendWord,← e,Function.update_eq_self]; simp [e]
    · simp only [List.cons_ne_nil,if_false,run_seq,run_prim,Prim.apply]
      rw [ih (j+1) _ (by simp [e] at h ⊢; omega)]
      simp [Function.update_of_ne hi,Function.update_idem,e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem run_padAt (q : Params) {i : Fin 42} (hi : i ≠ 15) (s : Store 42)
    (h : (s i).length ≤ q.maxLen) (h15 : s 15 = []) :
    run (padAt q i) s = Function.update s i (pad q (s i)) := by
  rw [padAt,run_seq,run_prim,run_padCh q hi _ _ _ (by simp [Prim.apply]; omega)]
  have e : Function.update s 15 [] = s := h15 ▸ Function.update_eq_self ..
  simp [Prim.apply,Function.update_idem,e,Function.update_of_ne hi,pad]

theorem lf_padCh (q : Params) (i : Fin 42) (r j : ℕ) : (padCh q i j r).LoopFree := by
  induction r generalizing j with
  | zero => trivial
  | succ r ih => exact ⟨lf_appendWord _ _,trivial,ih _⟩

theorem cf_padCh (q : Params) (i : Fin 42) (r j : ℕ) : (padCh q i j r).CoinFree := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    have a := cf_appendWord i (padBlock q j)
    simp only [Prog.CoinFree] at *; simp [padCh,Prog.coinFreeB, *]

theorem pc_padCh (q : Params) (i : Fin 42) (r j : ℕ) (h : j+r ≤ q.maxLen+1) :
    pcount (padCh q i j r) ≤ 1 + r*(MDL.padMax q+q.lenBits+5) := by
  induction r generalizing j with
  | zero => simp [padCh,Prog.nop,pcount]
  | succ r ih =>
    have hm := Nat.mul_le_mul_right q.blockLen (MDL.numBlocks_mono q (show j ≤ q.maxLen by omega))
    have hp : (padBlock q j).length ≤ MDL.padMax q + q.lenBits + 1 := by
      simp [padBlock,MDL.padMax,length_binEnc]; omega
    have h' := ih (j+1) (by omega)
    simp only [padCh,pcount,pc_appendWord,Nat.succ_mul]; omega

def candidates (q : Params) : Prog 42 :=
  .prim (.copy 1 0) ⨾ rdN 4 1 39 (q.maxLen+1) ⨾ rdN 5 1 39 (q.maxLen+1)

theorem candidates_other (q : Params) (s : Store 42) {i : Fin 42}
    (hi : i ∉ ([1,4,5,39] : List (Fin 42))) : run (candidates q) s i = s i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  obtain ⟨h1,h4,h5,h39⟩ := hi
  simp only [candidates,run_seq]
  rw [run_of_preserves _ (lf_rdN ..) (rdN_preserves h5 h1 h39 _),
    run_of_preserves _ (lf_rdN ..) (rdN_preserves h4 h1 h39 _),run_prim]
  simp [Prim.apply,h1]

theorem candidates_valid (q : Params) (a b : List Bool) (ha : a.length ≤ q.maxLen)
    (hb : b.length ≤ q.maxLen) :
    let S := run (candidates q) (inputStore 0 (encodeTuple [a,b]))
    S 4 = a ∧ S 5 = b := by
  simp only [candidates,run_seq,run_prim,Prim.apply]
  rw [run_rdN (o := 4) (x := 1) (d := 39) (by decide) (by decide) (by decide) a (encodeTuple [b]) _ _
    (by simp [inputStore,encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 5) (x := 1) (d := 39) (by decide) (by decide) (by decide) b [] _ _
    (by simp [encodeTuple_single]) (by simp [Function.update_apply,inputStore]) (by omega)]
  simp [Function.update_apply,inputStore]

def reject : Prog 42 := putW 41 (encodeTuple [[],[]])
def emit (q : Params) : Prog 42 := padAt q 4 ⨾ padAt q 5 ⨾ frmL 41 (MDL.padMax q) [4,5]

def verifyPair (q : Params) : Prog 42 :=
  .prim (.copy 9 4) ⨾ .prim (.copy 10 5) ⨾ frmL 11 q.maxLen [9,10] ⨾
    .prim (.eq 0 11 12) ⨾ .ifBit 12 (emit q) reject

def guarded (q : Params) : Prog 42 :=
  .prim (.copy 13 4) ⨾ dropL 13 q.maxLen ⨾ .prim (.copy 14 5) ⨾ dropL 14 q.maxLen ⨾
    .ifBlank 13 (.ifBlank 14 (verifyPair q) reject) reject

def decodeP (q : Params) := candidates q ⨾ guarded q

theorem run_emit (q : Params) (hq : q.Valid) (s : Store 42)
    (ha : (s 4).length ≤ q.maxLen) (hb : (s 5).length ≤ q.maxLen) (h15 : s 15 = []) (h41 : s 41 = []) :
    run (emit q) s 41 = encodeTuple [pad q (s 4),pad q (s 5)] := by
  rw [emit,run_seq,run_padAt q (by decide) _ ha h15,run_seq,
    run_padAt q (by decide) _ (by simpa using hb) (by simpa using h15)]
  rw [run_frmL 41 _ [4,5] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [Function.update_apply] <;>
      apply length_pad_le q hq <;> assumption)]
  simp [Function.update_apply,h41]

theorem run_verifyPair (q : Params) (hq : q.Valid) (s : Store 42)
    (ha : (s 4).length ≤ q.maxLen) (hb : (s 5).length ≤ q.maxLen)
    (h11 : s 11 = []) (h15 : s 15 = []) (h41 : s 41 = []) :
    run (verifyPair q) s 41 =
    if encodeTuple [s 4,s 5] = s 0 then encodeTuple [pad q (s 4),pad q (s 5)] else encodeTuple [[],[]] := by
  simp only [verifyPair,run_seq,run_prim,Prim.apply]
  rw [run_frmL_full 11 _ [9,10] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [Function.update_apply,ha,hb])]
  rw [run_ifBit]
  by_cases h : encodeTuple [s 4,s 5] = s 0
  · rw [if_pos h,if_pos (by simp [Function.update_apply,clrL,h11,h])]
    rw [run_emit q hq _ (by simpa [Function.update_apply,clrL] using ha)
      (by simpa [Function.update_apply,clrL] using hb) (by simpa [Function.update_apply,clrL] using h15)
      (by simpa [Function.update_apply,clrL] using h41)]
    simp [Function.update_apply,clrL]
  · rw [if_neg h,if_neg (by simp [Function.update_apply,clrL,h11,Ne.symm h])]
    simp [reject,run_putW]

theorem run_guarded (q : Params) (hq : q.Valid) (s : Store 42)
    (h11 : s 11 = []) (h15 : s 15 = []) (h41 : s 41 = []) :
    run (guarded q) s 41 = if (s 4).length ≤ q.maxLen ∧ (s 5).length ≤ q.maxLen ∧
      encodeTuple [s 4,s 5] = s 0 then encodeTuple [pad q (s 4),pad q (s 5)] else encodeTuple [[],[]] := by
  simp only [guarded,run_seq,run_prim,Prim.apply,run_dropL,run_ifBlank]
  by_cases ha : (s 4).length ≤ q.maxLen <;> by_cases hb : (s 5).length ≤ q.maxLen <;>
    simp [Function.update_apply,List.drop_eq_nil_iff,ha,hb,reject,run_putW]
  rw [run_verifyPair q hq _ (by simpa [Function.update_apply] using ha) (by simpa [Function.update_apply] using hb)
    (by simpa [Function.update_apply] using h11) (by simpa [Function.update_apply] using h15)
    (by simpa [Function.update_apply] using h41)]
  simp [Function.update_apply]

theorem decP_bad (q : Params) (x : List Bool)
    (h : ¬∃ a b, a.length ≤ q.maxLen ∧ b.length ≤ q.maxLen ∧ encodeTuple [a,b] = x) :
    decP q x = ([],[]) := by
  unfold decP
  split
  · next a b he =>
    rw [if_neg (fun (hab : a.length ≤ q.maxLen ∧ b.length ≤ q.maxLen) => h ⟨a,b,hab.1,hab.2,StreamCipher.Handler.decodeArgs_eq_some he⟩)]
  · rfl

theorem run_decodeP (q : Params) (hq : q.Valid) (x : List Bool) :
    run (decodeP q) (inputStore 0 x) 41 = decT q x := by
  let S := run (candidates q) (inputStore 0 x)
  have ho (i : Fin 42) (hi : i ∉ ([1,4,5,39] : List (Fin 42))) :
      S i = inputStore 0 x i := candidates_other q _ hi
  have e0 : S 0 = x := by rw [ho _ (by decide)]; simp [inputStore]
  rw [decodeP,run_seq]
  change run (guarded q) S 41 = _
  rw [run_guarded q hq S (by rw [ho _ (by decide)]; simp [inputStore])
    (by rw [ho _ (by decide)]; simp [inputStore]) (by rw [ho _ (by decide)]; simp [inputStore])]
  by_cases h : ∃ (a b : List Bool), a.length ≤ q.maxLen ∧ b.length ≤ q.maxLen ∧ encodeTuple [a,b] = x
  · obtain ⟨a,b,ha,hb,rfl⟩ := h
    obtain ⟨e4,e5⟩ := candidates_valid q a b ha hb
    change S 4 = a at e4
    change S 5 = b at e5
    simp [e0,e4,e5,ha,hb,decT,decP,StreamCipher.Handler.decodeArgs_two]
  · rw [if_neg (fun ⟨ha,hb,he⟩ => h ⟨_,_,ha,hb,he.trans e0⟩),decT,decP_bad q x h]

theorem lf_decodeP (q : Params) : (decodeP q).LoopFree := by
  have hr : reject.LoopFree := loopFree_putW ..
  have hp (i : Fin 42) : (padAt q i).LoopFree := ⟨trivial,lf_padCh ..⟩
  have he : (emit q).LoopFree := ⟨hp _,hp _,lf_frmL ..⟩
  have hv : (verifyPair q).LoopFree := ⟨trivial,trivial,lf_frmL ..,trivial,he,hr⟩
  exact ⟨⟨trivial,lf_rdN ..,lf_rdN ..⟩,trivial,lf_dropL ..,trivial,lf_dropL ..,⟨hv,hr⟩,hr⟩

theorem cf_decodeP (q : Params) : (decodeP q).CoinFree := by
  have h1 := cf_padCh q 4 (q.maxLen+1) 0
  have h2 := cf_padCh q 5 (q.maxLen+1) 0
  have h3 := cf_frmL 41 (MDL.padMax q) [4,5]
  have h4 := cf_frmL 11 q.maxLen [9,10]
  have h5 := coinFree_putW (41 : Fin 42) (encodeTuple [[],[]])
  have h6 := cf_rdN (4 : Fin 42) 1 39 (q.maxLen+1)
  have h7 := cf_rdN (5 : Fin 42) 1 39 (q.maxLen+1)
  have h8 := cf_dropL (13 : Fin 42) q.maxLen
  have h9 := cf_dropL (14 : Fin 42) q.maxLen
  simp only [Prog.CoinFree] at *
  simp [decodeP,candidates,guarded,verifyPair,emit,reject,padAt,Prog.coinFreeB, *]

def decodeBound (q : Params) : ℕ :=
  100*(1+q.maxLen+q.lenBits+MDL.padMax q)*(q.maxLen+1)

theorem pc_decodeP (q : Params) : pcount (decodeP q) ≤ decodeBound q := by
  have h1 := pc_padCh q 4 (q.maxLen+1) 0 (by omega)
  have h2 := pc_padCh q 5 (q.maxLen+1) 0 (by omega)
  have hw : (encodeTuple [[],[]]).length = 2 := rfl
  simp [decodeP,candidates,guarded,verifyPair,emit,reject,padAt,pcount,pcount_putW,pcount_dropL,
    pcount_rdN,pcount_frmL,hw,decodeBound]
  nlinarith

/-- Compiled bounded decoder for use inside the carry machine. -/
noncomputable def decMP (q : Params) := pM (decodeP q) (outBound q)

theorem run_decMP (q : Params) (hq : q.Valid) (x : List Bool) (h : x.length ≤ outBound q) :
    (decMP q).run x = PMF.pure (decT q x) := by
  rw [decMP,run_pM _ (lf_decodeP q) (cf_decodeP q) _ _ h,run_decodeP q hq]

theorem deterministic_decMP (q : Params) : (decMP q).Deterministic :=
  Kit.deterministic_machineC (.prog (decodeP q)) (cf_decodeP q) _ _ _

theorem cost_decMP (q : Params) :
    (decMP q).cost ≤ KM * (outBound q + decodeBound q + 1)^2 :=
  (cost_pM_le _ (lf_decodeP q) _).trans (by gcongr; exact pc_decodeP q)

/-- A single quartic cost bound covers all padding parameters. -/
theorem cost_decMP_uniform : ∃ K : ℕ, ∀ q : Params,
    (decMP q).cost ≤ K * (q.maxLen+q.lenBits+q.blockLen+1)^4 := by
  refine ⟨KM * 207^2,fun q => ?_⟩
  let z := q.maxLen+q.lenBits+q.blockLen+1
  have hp : MDL.padMax q ≤ z := by
    unfold MDL.padMax numBlocks
    exact (Nat.div_mul_le_self _ _).trans (by dsimp [z]; omega)
  have h0 : 1 ≤ z := by dsimp [z]; omega
  have h1 : 1+q.maxLen+q.lenBits+MDL.padMax q ≤ 2*z := by dsimp [z] at *; omega
  have h2 : q.maxLen+1 ≤ z := by dsimp [z]; omega
  have hd := Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2
  have hh : outBound q + decodeBound q + 1 ≤ 207*z^2 := by
    unfold outBound decodeBound
    nlinarith [Nat.mul_le_mul h0 h0, Nat.mul_le_mul_left z h0]
  calc _ ≤ KM * (outBound q + decodeBound q + 1)^2 := cost_decMP q
       _ ≤ KM * (207*z^2)^2 := by gcongr
       _ = _ := by change _ = KM * 207^2 * z^4; ring

end Foundations.MerkleDamgard.MDP
