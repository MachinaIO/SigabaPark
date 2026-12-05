import Definitions.Def_Foundations_Impl_GenericThresholdSig_Packer

/-! # Select a server's component from a framed tuple by its unary index -/
namespace Foundations.GenericThresholdSig.SelectTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP

def skipP (B : ℕ) : Prog 42 :=
  .ifBlank 21 (Prog.nop 21) (rdN 22 20 39 (B+1) ⨾ .prim (.clear 22) ⨾ .prim (.tail 21))

def skip (B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 20
  | n+1 => skipP B ⨾ skip B n

theorem skip_shape (B n : ℕ) : (skip B n).LoopFree ∧ (skip B n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    have h := cf_rdN (22 : Fin 42) 20 39 (B+1)
    have c : (skipP B).CoinFree := by simpa [skipP,Prog.nop,Prog.CoinFree,Prog.coinFreeB] using h
    exact ⟨⟨⟨trivial,lf_rdN ..,trivial,trivial⟩,ih.1⟩,SchnorrM.SchnorrImpl.cf_seq c ih.2⟩

theorem skip_count (B n : ℕ) : pcount (skip B n) = n*(8*(B+1)+6)+1 := by
  induction n with
  | zero => simp [skip,Prog.nop,pcount]
  | succ n ih => simp only [skip,skipP,pcount,pcount_rdN,Prog.nop,ih]; rw [Nat.succ_mul n]; omega

def state (s : Store 42) (xs : List Word) (i : ℕ) :=
  Function.update (Function.update s 20 (encodeTuple xs)) 21 (unary i)

theorem skip_run (B n : ℕ) (s : Store 42) (xs : List Word) (i : ℕ)
    (hs : s 22 = []) (hd : s 39 = []) (hi : i ≤ n) (hx : i ≤ xs.length)
    (hb : ∀ w ∈ xs, w.length ≤ B) :
    run (skip B n) (state s xs i) = state s (xs.drop i) 0 := by
  induction n generalizing xs i with
  | zero => have : i = 0 := by omega
            simp [this,skip,run_nop]
  | succ n ih =>
    rw [skip,run_seq]
    cases i with
    | zero =>
      have he : run (skipP B) (state s xs 0) = state s xs 0 := by simp [skipP,run_ifBlank,state,unary,run_nop]
      rw [he,ih xs 0 (by omega) (by omega) hb]
    | succ i =>
      cases xs with
      | nil => simp at hx
      | cons w ws =>
        have ht : w.length ≤ B := hb w (by simp)
        have he : run (skipP B) (state s (w::ws) (i+1)) = state s ws i := by
          rw [skipP,run_ifBlank,if_neg (by simp [state,unary,List.replicate_succ]),run_seq,
            run_rdN (by decide) (by decide) (by decide) w (encodeTuple ws) _ _
              (by simp [state,encodeTuple_cons]) (by simp [state,hd]) (by omega),
            run_seq,run_prim,run_prim]
          funext j
          by_cases j=20 <;> by_cases j=21 <;> by_cases j=22 <;>
            simp_all [state,Function.update_apply,Prim.apply,unary,List.replicate_succ]
        rw [he,ih ws i (by omega) (by simp at hx; omega) (fun w hw => hb w (by simp [hw]))]
        simp

/-- Register 20 contains the framed key vector and 21 the zero-based unary index.
Register 23 receives the selected component. -/
def select (B n : ℕ) : Prog 42 := skip B n ⨾ rdN 23 20 39 (B+1)

theorem select_run (B n : ℕ) (s : Store 42) (xs : List Word) (i : Fin xs.length)
    (hc : xs.length ≤ n) (hs : s 22 = []) (hd : s 39 = []) (he : s 23 = [])
    (hb : ∀ w ∈ xs, w.length ≤ B) :
    run (select B n) (state s xs i) =
      Function.update (Function.update (state s (xs.drop i) 0) 23 xs[i]) 20 (encodeTuple (xs.drop (i+1))) := by
  have hdrop : xs.drop i = xs[i] :: xs.drop (i+1) := List.drop_eq_getElem_cons i.isLt
  rw [select,run_seq,skip_run _ _ _ _ _ hs hd (by omega) (by omega) hb,
    run_rdN (by decide) (by decide) (by decide) xs[i] (encodeTuple (xs.drop (i+1))) _ _
      (by simp only [state,Function.update_of_ne (by decide : (20:Fin 42) ≠ 21),Function.update_self]; rw [hdrop,encodeTuple_cons]) (by simp [state,hd])
      (by have h := hb xs[i] (List.getElem_mem ..); omega)]
  simp [state,he]

end Foundations.GenericThresholdSig.SelectTape
