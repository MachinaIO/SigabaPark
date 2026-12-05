import Definitions.Def_Foundations_FeistelRoundTape

namespace Foundations.FeistelWireTape
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM Turing

abbrev W := List Bool
def bound (pp : W) (k n : ℕ) := 16*(pp.length+k+n+1)
def pack (k n B : ℕ) (rev : Bool) : Prog 42 :=
  mvL 1 10 k ⨾ mvL 2 10 k ⨾ mvL 3 11 n ⨾
  if rev then frmL 41 B [10,2,1,11,3] else frmL 41 B [1,2,10,3,11]
def finish (n B : ℕ) (rev : Bool) : Prog 42 :=
  if rev then mvL 13 12 n ⨾ frmL 41 B [13] else mvL 12 13 n ⨾ frmL 41 B [12]

theorem pack_flags (k n B : ℕ) (rev : Bool) : (pack k n B rev).LoopFree ∧ (pack k n B rev).CoinFree := by
  have h₁ := cf_mvL (1:Fin 42) 10 k
  have h₂ := cf_mvL (2:Fin 42) 10 k
  have h₃ := cf_mvL (3:Fin 42) 11 n
  have h₄ := cf_frmL (41:Fin 42) B [10,2,1,11,3]
  have h₅ := cf_frmL (41:Fin 42) B [1,2,10,3,11]
  simp only [Prog.CoinFree] at *
  cases rev <;> simp [pack,Prog.LoopFree,Prog.coinFreeB,lf_mvL,lf_frmL, *]

theorem finish_flags (n B : ℕ) (rev : Bool) : (finish n B rev).LoopFree ∧ (finish n B rev).CoinFree := by
  have h₁ := cf_mvL (13:Fin 42) 12 n
  have h₂ := cf_mvL (12:Fin 42) 13 n
  have h₃ := cf_frmL (41:Fin 42) B [13]
  have h₄ := cf_frmL (41:Fin 42) B [12]
  simp only [Prog.CoinFree] at *
  cases rev <;> simp [finish,Prog.LoopFree,Prog.coinFreeB,lf_mvL,lf_frmL, *]

noncomputable def preM (pp : W) (k n : ℕ) (rev : Bool) :=
  let B := bound pp k n
  parseM [9,10,11] (pack k n B rev) B B
noncomputable def postM (pp : W) (k n : ℕ) (rev : Bool) :=
  let B := bound pp k n
  parseM [9,10,11,12,13] (finish n B rev) B B

theorem pre_law (pp a b c l r : W) (k n : ℕ) (rev : Bool)
    (ha : a.length=k) (hb : b.length=k) (hc : c.length=k) (hl : l.length=n) (hr : r.length=n) :
    (preM pp k n rev).run (encodeTuple [pp,a++b++c,l++r]) =
      PMF.pure (if rev then encodeTuple [c,b,a,r,l] else encodeTuple [a,b,c,l,r]) := by
  let B := bound pp k n
  have hi : (encodeTuple [pp,a++b++c,l++r]).length ≤ B := by
    simp [B,bound,GGM.length_encodeTuple',ha,hb,hc,hl,hr];omega
  rw [preM,run_parseM _ (by unfold Reserved;decide) _ (pack_flags ..).1 (pack_flags ..).2 _ _ _ rfl
    (by simp [bound,ha,hb,hc,hl,hr];omega) hi]
  have ht := List.take_left' (l₂ := b++c) ha
  have hd := List.drop_left' (l₂ := b++c) ha
  have ht' := List.take_left' (l₂ := c) hb
  have hd' := List.drop_left' (l₂ := c) hb
  have ht'' := List.take_left' (l₂ := r) hl
  have hd'' := List.drop_left' (l₂ := r) hl
  cases rev <;> simp only [pack,run_seq,run_mvL (by decide : (1:Fin 42) ≠ 10),
    run_mvL (by decide : (2:Fin 42) ≠ 10),run_mvL (by decide : (3:Fin 42) ≠ 11),
    Bool.false_eq_true,ite_false,ite_true] <;>
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      simp [ld,updApp,Function.update_apply,List.append_assoc,ht,hd,ht',hd',ht'',hd'',bound,ha,hb,hc,hl,hr];omega)] <;>
    simp [ld,updApp,Function.update_apply,List.append_assoc,ht,hd,ht',hd',ht'',hd'']

theorem post_law (pp a b c l r : W) (k n : ℕ) (rev : Bool)
    (ha : a.length=k) (hb : b.length=k) (hc : c.length=k) (hl : l.length=n) (hr : r.length=n) :
    (postM pp k n rev).run (encodeTuple [a,b,c,l,r]) = PMF.pure (encodeTuple [if rev then r++l else l++r]) := by
  have hi : (encodeTuple [a,b,c,l,r]).length ≤ bound pp k n := by
    simp [bound,GGM.length_encodeTuple',ha,hb,hc,hl,hr];omega
  rw [postM,run_parseM _ (by unfold Reserved;decide) _ (finish_flags ..).1 (finish_flags ..).2 _ _ _ rfl
    (by simp [bound,ha,hb,hc,hl,hr];omega) hi]
  cases rev <;> simp only [finish,Bool.false_eq_true,ite_false,ite_true,run_seq,
    run_mvL (by decide : (12:Fin 42) ≠ 13),run_mvL (by decide : (13:Fin 42) ≠ 12)] <;>
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      simp [ld,updApp,Function.update_apply,hl,hr,bound];omega)] <;>
    simp [ld,updApp,Function.update_apply,List.take_of_length_le hl.le,List.take_of_length_le hr.le]

def costBound (pp : W) (k n : ℕ) := KM*(100*bound pp k n+10*(k+n)+60)^2

theorem costs (pp : W) (k n : ℕ) (rev : Bool) :
    (preM pp k n rev).cost ≤ costBound pp k n ∧ (postM pp k n rev).cost ≤ costBound pp k n := by
  constructor
  · apply (cost_parseM_le _ (pack_flags ..).1 _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    cases rev <;> simp [pack,pcount,pcount_mvL,pcount_frmL] <;> omega
  · apply (cost_parseM_le _ (finish_flags ..).1 _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    cases rev <;> simp [finish,pcount,pcount_mvL,pcount_frmL] <;> omega

theorem deterministic (pp : W) (k n : ℕ) (rev : Bool) :
    (preM pp k n rev).Deterministic ∧ (postM pp k n rev).Deterministic := by
  have detP (P : Prog 42) (hc : P.CoinFree) (m : ℕ) : (pM P m).Deterministic :=
    Kit.deterministic_machineC (.prog P) hc _ _ _
  constructor
  · apply detP
    exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(pack_flags ..).2⟩
  · apply detP
    exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(finish_flags ..).2⟩

end Foundations.FeistelWireTape
