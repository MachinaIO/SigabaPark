import Definitions.Def_Foundations_Impl_GenericThresholdSig_PackStep

/-! # Bounded packer for public and secret key lists -/
namespace Foundations.GenericThresholdSig.PackTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP Turing

def secrets (idx : Bool) (i : ℕ) : List Key → List Word
  | [] => []
  | k :: ks => secret idx i k.2 :: secrets idx (i+1) ks

def rows (idx : Bool) (B i : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 0
  | n+1 => step idx i B ⨾ rows idx B (i+1) n

theorem rows_shape (idx : Bool) (B i n : ℕ) : (rows idx B i n).LoopFree ∧ (rows idx B i n).CoinFree := by
  induction n generalizing i with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih => exact ⟨⟨(shape ..).1,(ih _).1⟩,SchnorrM.SchnorrImpl.cf_seq (shape ..).2 (ih _).2⟩

theorem rows_count (idx : Bool) (B i n : ℕ) (h : i+n ≤ B) :
    pcount (rows idx B i n) ≤ n*(120*(B+1))+1 := by
  induction n generalizing i with
  | zero => simp [rows,pcount,Prog.nop]
  | succ n ih =>
    have a := ih (i+1) (by omega)
    have b := count_step idx i B (by omega)
    simp only [rows,pcount]
    rw [Nat.succ_mul]
    omega

theorem rows_run (idx : Bool) (B i : ℕ) (ks : List Key) (pk sk : Word)
    (hi : i+ks.length ≤ B) (hw : ∀ k ∈ ks, k.1.length ≤ B ∧ k.2.length ≤ B) :
    run (rows idx B i ks.length) (store (encodeTuple (ks.map NormalizeKey.wire)) pk sk) =
      store [] (pk ++ encodeTuple (ks.map Prod.fst)) (sk ++ encodeTuple (secrets idx i ks)) := by
  induction ks generalizing i pk sk with
  | nil => simp [rows,secrets,run_nop,encodeTuple_nil]
  | cons k ks ih =>
    obtain ⟨h1,h2⟩ := hw k (by simp)
    simp only [List.length_cons] at hi
    simp only [List.length_cons,List.map_cons,encodeTuple_cons,rows,run_seq,secrets]
    rw [run_step idx i B k _ _ _ h1 h2 (by omega),ih (i+1) _ _ (by omega) (fun k hk => hw k (by simp [hk]))]
    simp [List.append_assoc]

def cap (B n : ℕ) := (n+1)*(10*(B+1))
def packP (idx : Bool) (L B n : ℕ) : Prog 42 :=
  dropL 0 L ⨾ rows idx B 0 n ⨾ .prim (.copy 12 10) ⨾ frmL 41 (cap B n) [10,12,11]

noncomputable def packM (idx : Bool) (L B n : ℕ) := boundedM (packP idx L B n) (L+cap B n)

theorem pack_shape (idx : Bool) (L B n : ℕ) : (packP idx L B n).LoopFree ∧ (packP idx L B n).CoinFree :=
  ⟨⟨lf_dropL ..,(rows_shape ..).1,trivial,lf_frmL ..⟩,
   SchnorrM.SchnorrImpl.cf_seq (cf_dropL ..) (SchnorrM.SchnorrImpl.cf_seq (rows_shape ..).2 (SchnorrM.SchnorrImpl.cf_seq rfl (cf_frmL ..)))⟩

theorem tuple_len {α : Type} (f : α → Word) (ks : List α) (B : ℕ) (h : ∀ k ∈ ks, (f k).length ≤ B) :
    (encodeTuple (ks.map f)).length ≤ ks.length*(2*B+1) := by
  induction ks with
  | nil => simp [encodeTuple_nil]
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    simp only [List.map_cons,encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,List.length_cons]
    rw [Nat.succ_mul as.length]
    omega

theorem secrets_len (idx : Bool) (i B : ℕ) (ks : List Key) (hi : i+ks.length ≤ B)
    (hw : ∀ k ∈ ks, k.2.length ≤ B) :
    (encodeTuple (secrets idx i ks)).length ≤ ks.length*(8*B+5) := by
  induction ks generalizing i with
  | nil => simp [secrets,encodeTuple_nil]
  | cons k ks ih =>
    simp only [List.length_cons] at hi
    have hs := hw k (by simp)
    have ht := ih (i+1) (by omega) (fun k hk => hw k (by simp [hk]))
    have hl : (secret idx i k.2).length ≤ 4*B+2 := by
      cases idx <;> simp [secret,GenericThresholdDec.serverKey,unary,GGM.length_encodeTuple'] <;> omega
    simp only [secrets,encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,List.length_cons]
    rw [Nat.succ_mul ks.length]
    omega

theorem run_packM (idx : Bool) (pre : Word) (B : ℕ) (ks : List Key)
    (hn : ks.length ≤ B) (hw : ∀ k ∈ ks, k.1.length ≤ B ∧ k.2.length ≤ B) :
    (packM idx pre.length B ks.length).run (pre ++ encodeTuple (ks.map NormalizeKey.wire)) =
      PMF.pure (encodeTuple [encodeTuple (ks.map Prod.fst),encodeTuple (ks.map Prod.fst),
        encodeTuple (secrets idx 0 ks)]) := by
  have cap' (a : ℕ) (ha : a ≤ 10*(B+1)) : ks.length*a ≤ cap B ks.length := by
    exact Nat.mul_le_mul (by omega) ha
  have hl := (tuple_len NormalizeKey.wire ks (4*B+2) (by
    intro k hk; obtain ⟨h₁,h₂⟩ := hw k hk; simp [NormalizeKey.wire,GGM.length_encodeTuple']; omega)).trans (cap' _ (by omega))
  have hp := (tuple_len Prod.fst ks B (fun k hk => (hw k hk).1)).trans (cap' _ (by omega))
  have hs := (secrets_len idx 0 B ks (by simpa using hn) (fun k hk => (hw k hk).2)).trans (cap' _ (by omega))
  rw [packM,run_boundedM _ (pack_shape ..).1 (pack_shape ..).2]
  rw [List.take_of_length_le (by simp only [List.length_append]; omega)]
  rw [packP,run_seq,run_dropL]
  have he : Function.update (inputStore (0:Fin 42) (pre ++ encodeTuple (ks.map NormalizeKey.wire))) 0
      (((inputStore (0:Fin 42) (pre ++ encodeTuple (ks.map NormalizeKey.wire))) 0).drop pre.length) =
      store (encodeTuple (ks.map NormalizeKey.wire)) [] [] := by
    funext j
    simp [store,inputStore,Function.update_apply]
    split_ifs <;> simp_all
  rw [he,run_seq,rows_run idx B 0 ks [] [] (by simpa using hn) hw,run_seq,run_prim]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [Prim.apply,store,inputStore,hp,hs])]
  simp [Prim.apply,store,inputStore]

theorem pack_cost (idx : Bool) (L B n : ℕ) (hn : n ≤ B) :
    (packM idx L B n).cost ≤ (KM + 6*3^42*65*241) * (2*L + 400*(n+1)*(B+1))^2 := by
  apply (cost_boundedM_le _ (pack_shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := rows_count idx B 0 n (by omega)
  simp [packP,pcount,pcount_dropL,pcount_frmL,cap]
  nlinarith

end Foundations.GenericThresholdSig.PackTape
