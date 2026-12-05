import Definitions.Def_Foundations_ROMKDFCacheEncoding
/-! # Writing a KDF cache entry and logging a submission on tape -/
namespace Foundations.ROMKDF.CacheWrite
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM GGM ROM

/-- Prepend one already encoded entry to the old table. -/
def freshP (B : ℕ) : Prog 42 :=
  .prim (.copy 4 10) ⨾ .prim (.snoc 5 false) ⨾ .prim (.copy 6 26) ⨾
    frmL 7 B [4,5,6] ⨾ frmN 31 7 B ⨾ mvL 31 11 B

def setCache (B : ℕ) (fresh : Bool) : Prog 42 :=
  if fresh then freshP B else .prim (.copy 31 11)

def finish (B : ℕ) : Prog 42 :=
  frmN 32 10 B ⨾ mvL 32 24 B ⨾ .prim (.tail 25) ⨾
  frmL 33 B [31,32,25] ⨾ frmL 41 B [26,33]

def cacheWord (fresh : Bool) (q y old : Word) :=
  if fresh then MultiTapeTM.frame (encE (q,false,y))++old else old

def nextWord (c q old rem : Word) := encodeTuple [c,MultiTapeTM.frame q++old,rem.tail]

private theorem fresh_run (B : ℕ) (s : Store 42) (h5 : s 5=[]) (h7 : s 7=[]) (h31 : s 31=[])
    (hq : (s 10).length≤B) (hy : (s 26).length≤B) (hb : 1≤B) (hc : (s 11).length≤B)
    (he : (encE (s 10,false,s 26)).length≤B) :
    let z := run (freshP B) s
    z 31 = cacheWord true (s 10) (s 26) (s 11) ∧
    ∀ i : Fin 42, i.val=10 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ 32 ≤ i.val → z i = s i := by
  unfold freshP
  simp only [run_seq,run_prim]
  generalize et : Prim.apply (.copy (6 : Fin 42) 26) _ = t
  have ht (i : Fin 42) : t i = if i=6 then s 26 else if i=5 then [false] else if i=4 then s 10 else s i := by
    simp [← et,Prim.apply,Function.update_apply,h5]
  rw [run_frmL_full 7 B _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl|rfl) <;> simp [ht,hq,hy,hb])]
  generalize eu : Function.update _ (7 : Fin 42) _ = u
  have hu7 : u 7=encE (s 10,false,s 26) := by simp [← eu,ht,h7,encE]
  have hu (i : Fin 42) (hi : 7 < i.val) : u i=s i := by
    rw [← eu,Function.update_of_ne (by intro e; subst i; omega),
      clrL_apply_of_not_mem _ _ (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro (rfl|rfl|rfl) <;> omega),ht]
    split_ifs <;> subst_vars <;> simp_all
  rw [run_frmN (by decide) B _ (by rw [hu7]; exact he),run_mvL (by decide) B]
  simp only [hu7,Function.update_apply]
  constructor
  · simp [hu 11 (by decide),hu 31 (by decide),h31,cacheWord,List.take_of_length_le hc]
  · intro i hi
    have h := hu i (by omega)
    split_ifs <;> subst_vars <;> simp_all

theorem run_set (B : ℕ) (f : Bool) (s : Store 42) (h5 : s 5=[]) (h7 : s 7=[]) (h31 : s 31=[])
    (hq : (s 10).length≤B) (hy : (s 26).length≤B) (hb : 1≤B) (hc : (s 11).length≤B)
    (he : (encE (s 10,false,s 26)).length≤B) :
    let z := run (setCache B f) s
    z 31 = cacheWord f (s 10) (s 26) (s 11) ∧
    ∀ i : Fin 42, i.val=10 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ 32 ≤ i.val → z i = s i := by
  cases f with
  | true => exact fresh_run B s h5 h7 h31 hq hy hb hc he
  | false =>
    refine ⟨by simp [setCache,run_prim,Prim.apply,cacheWord],?_⟩
    intro i hi
    have hn : i≠31 := by intro e; subst i; omega
    simp [setCache,run_prim,Prim.apply,hn]

theorem run_finish (B : ℕ) (s : Store 42) (h32 : s 32=[]) (h33 : s 33=[]) (h41 : s 41=[])
    (hq : (s 10).length≤B) (hk : (s 24).length≤B) (hc : (s 31).length≤B)
    (hl : (MultiTapeTM.frame (s 10)++s 24).length≤B) (hr : (s 25).tail.length≤B)
    (hy : (s 26).length≤B) (hs : (nextWord (s 31) (s 10) (s 24) (s 25)).length≤B) :
    run (finish B) s 41 = encodeTuple [s 26,nextWord (s 31) (s 10) (s 24) (s 25)] := by
  rw [finish,run_seq,run_frmN (by decide) _ _ hq,run_seq,run_mvL (by decide),run_seq,run_prim]
  generalize et : Prim.apply (.tail (25 : Fin 42)) _ = t
  have ht (i : Fin 42) : t i = if i=25 then (s 25).tail else if i=24 then [] else
      if i=32 then MultiTapeTM.frame (s 10)++s 24 else if i=10 then [] else s i := by
    simp [← et,Prim.apply,Function.update_apply,h32,List.take_of_length_le hk,List.drop_eq_nil_of_le hk] <;> split_ifs <;> simp_all
  rw [run_seq,run_frmL_full 33 B _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl|rfl) <;> simp [ht,hc,hl,hr] <;> first | simpa using hl | simpa using hr)]
  generalize eu : Function.update _ (33 : Fin 42) _ = u
  have hu33 : u 33=nextWord (s 31) (s 10) (s 24) (s 25) := by simp [← eu,ht,h33,nextWord]
  have hu26 : u 26=s 26 := by simp [← eu,clrL,ht]
  have hu41 : u 41=[] := by simp [← eu,clrL,ht,h41]
  rw [run_frmL _ B _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl) <;> simp [hu26,hu33,hy,hs])]
  simp [hu33,hu26,hu41]

theorem lf_set (B : ℕ) (f : Bool) : (setCache B f).LoopFree := by
  cases f
  · trivial
  · exact ⟨trivial,trivial,trivial,lf_frmL ..,lf_frmN ..,lf_mvL ..⟩
theorem cf_set (B : ℕ) (f : Bool) : (setCache B f).CoinFree := by
  cases f
  · rfl
  · unfold setCache freshP
    simp only [ite_true,decide_true,Bool.true_eq]
    repeat' first | exact cf_frmL .. | exact cf_frmN .. | exact cf_mvL .. | rfl | apply EtMR.cf_seq2
theorem lf_finish (B : ℕ) : (finish B).LoopFree :=
  ⟨lf_frmN ..,lf_mvL ..,trivial,lf_frmL ..,lf_frmL ..⟩
theorem cf_finish (B : ℕ) : (finish B).CoinFree := by
  unfold finish
  repeat' first | exact cf_frmL .. | exact cf_frmN .. | exact cf_mvL .. | rfl | apply EtMR.cf_seq2

theorem count_set (B : ℕ) (f : Bool) : pcount (setCache B f) ≤ 30*(B+1) := by
  cases f <;> simp [setCache,freshP,pcount,pcount_frmL,pcount_frmN,pcount_mvL] <;> omega

theorem count_finish (B : ℕ) : pcount (finish B) ≤ 40*(B+1) := by
  simp [finish,pcount,pcount_frmN,pcount_mvL,pcount_frmL]; omega

end Foundations.ROMKDF.CacheWrite
