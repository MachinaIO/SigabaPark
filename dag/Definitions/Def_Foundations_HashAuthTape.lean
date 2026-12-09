import Definitions.Def_Foundations_HashPrediction
import Definitions.Def_Foundations_GlueP_Bounded

/-!
# Tape programs for one-time hash authentication

Boneh–Shoup v0.6, Theorem 7.12, p. 276. The signing program replaces the
MAC parameter field with the hash parameter field. Verification carries the
proposed tag across the hash call and compares it with the decoded hash output.
A length check on the complete verification input sends oversized inputs to a
dummy hash job with an impossible tag longer than the hash machine clock.
-/
namespace Foundations.HashAuthTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
abbrev Word := List Bool

def guardedP (P : Prog 42) (N : ℕ) (d : Word) : Prog 42 :=
  .prim (.copy 38 0) ⨾ dropL 38 N ⨾
    .ifBlank 38 P (putW 41 d)

theorem guarded_shape (P : Prog 42) (hl : P.LoopFree) (hc : P.CoinFree) (N : ℕ) (d : Word) :
    (guardedP P N d).LoopFree ∧ (guardedP P N d).CoinFree := by
  refine ⟨⟨trivial, lf_dropL .., hl, loopFree_putW ..⟩, ?_⟩
  have h₁ := cf_dropL (38 : Fin 42) N
  have h₂ := coinFree_putW (41 : Fin 42) d
  simp only [guardedP, Prog.CoinFree, Prog.coinFreeB, Bool.true_and, Bool.and_eq_true]
  exact ⟨h₁,hc,h₂⟩

noncomputable def guarded (P : Prog 42) (N : ℕ) (d : Word) := boundedM (guardedP P N d) N

theorem guarded_run (P : Prog 42) (hl : P.LoopFree) (hc : P.CoinFree) (N : ℕ) (d x : Word) :
    (guarded P N d).run x =
      PMF.pure (if x.length ≤ N then Prog.run P (inputStore 0 x) 41 else d) := by
  rw [guarded, run_boundedM _ (guarded_shape P hl hc N d).1 (guarded_shape P hl hc N d).2]
  simp only [guardedP, run_seq, run_prim, Prim.apply, run_dropL, Function.update_self,
    run_ifBlank, Function.update_idem]
  by_cases hx : x.length ≤ N
  · have hd : x.drop N = [] := List.drop_eq_nil_iff.mpr hx
    simp [inputStore, List.take_of_length_le (by omega : x.length ≤ N+1), hd, hx,
      Function.update_eq_self_iff]
    have eq : Function.update (inputStore (0 : Fin 42) x) 38 [] = inputStore 0 x := by
      apply Function.update_eq_self_iff.mpr
      simp [inputStore]
    exact congrArg (fun s => PMF.pure (P.run s 41)) eq
  · have hd : (x.take (N+1)).drop N ≠ [] := by
      simp only [ne_eq, List.drop_eq_nil_iff, List.length_take]; omega
    simp [inputStore, hd, hx, run_putW]

def signP (old new : Word) (N : ℕ) : Prog 42 :=
  dropL 0 (MultiTapeTM.frame old).length ⨾ putW 41 (MultiTapeTM.frame new) ⨾ mvL 41 0 N

theorem sign_shape (a b : Word) (N : ℕ) :
    (signP a b N).LoopFree ∧ (signP a b N).CoinFree := by
  exact ⟨⟨lf_dropL .., loopFree_putW .., lf_mvL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (cf_dropL ..)
      (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_mvL ..))⟩

theorem sign_out (a b k m : Word) (N : ℕ) (h : (encodeTuple [k,m]).length ≤ N) :
    run (signP a b N) (inputStore 0 (encodeTuple [a,k,m])) 41 = encodeTuple [b,k,m] := by
  rw [signP, run_seq, run_dropL, run_seq, run_putW, run_mvL (by decide : (41 : Fin 42) ≠ 0)]
  simp [Prog.encodeTuple_cons a, Prog.encodeTuple_cons b, inputStore,
    List.take_of_length_le h]

def prepP (new : Word) (N : ℕ) : Prog 42 :=
  rdL 0 39 (N+1) [1,2,3,4] ⨾ putW 5 new ⨾ frmL 6 N [5,2,3] ⨾ frmL 41 (8*N+8) [6,4]

theorem prep_shape (b : Word) (N : ℕ) :
    (prepP b N).LoopFree ∧ (prepP b N).CoinFree :=
  ⟨⟨lf_rdL .., loopFree_putW .., lf_frmL .., lf_frmL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
      (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..)))⟩

theorem prep_out (a b k m t : Word) (N : ℕ) (hb : b.length ≤ N)
    (hx : (encodeTuple [a,k,m,t]).length ≤ N) :
    run (prepP b N) (inputStore 0 (encodeTuple [a,k,m,t])) 41 =
      encodeTuple [encodeTuple [b,k,m],t] := by
  have h := hx
  simp [GGM.length_encodeTuple'] at h
  rw [prepP,run_seq,run_rdL_input [1,2,3,4] (by unfold Reserved; decide) (N+1) [a,k,m,t] rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> omega)
    _ (by simp [inputStore]) (by simp [inputStore])
    (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;> simp [inputStore])
    (by intro i hi h0; simp [inputStore,h0]),run_seq,run_putW,run_seq]
  rw [run_frmL_full 6 N [5,2,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL 41 (8*N+8) [6,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]

/-- Decode the (possibly malformed) output first, then compare two *raw* words. -/
def compareP (N : ℕ) : Prog 42 :=
  rdL 0 39 (N+1) [1,2] ⨾ .prim (.eq 1 2 3) ⨾ frmL 41 1 [3]

theorem cmp_shape (N : ℕ) : (compareP N).LoopFree ∧ (compareP N).CoinFree :=
  ⟨⟨lf_rdL ..,trivial,lf_frmL ..⟩, SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..)
    (SchnorrM.SchnorrImpl.cf_seq rfl (cf_frmL ..))⟩

theorem cmp_out (u t : Word) (N : ℕ) (hu : u.length ≤ N) (ht : t.length ≤ N) :
    run (compareP N) (inputStore 0 (encodeTuple [u,t])) 41 =
      encodeTuple [[decide (u=t)]] := by
  rw [compareP,run_seq,run_rdL_input [1,2] (by unfold Reserved; decide) (N+1) [u,t] rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> omega)
    _ (by simp [inputStore]) (by simp [inputStore])
    (by intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [inputStore])
    (by intro i hi h0; simp [inputStore,h0]),run_seq,run_prim]
  rw [run_frmL 41 1 [3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; subst i; simp [Prim.apply])]
  simp [ld,updApp,Prim.apply]

end Foundations.HashAuthTape
