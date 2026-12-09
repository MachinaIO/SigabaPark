import Definitions.Def_Foundations_EncodedPRFPadForward
import Definitions.Def_Foundations_EncodedPRFExperiment

/-! # Bitwise to blockwise PRF for every clocked machine (Theorem 6.10)
The handler rejects oversized requests by forwarding the empty block sequence, which
the source block oracle rejects. A full extra block is permitted at the upper endpoint. -/
namespace Foundations.EncodedPRFPadGame
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP
open EncodedPRF EncodedPRFForward EncodedPRFPadForward

def read (N : ℕ) (q : W) : Option (Relay.WordLe N) :=
  if h : q.length ≤ N then some ⟨q,h⟩ else none

noncomputable def parse (n L : ℕ) (q : W) : Option (Blocks n L) := open Classical in
  if h : ∃ v : Blocks n L, flatten v = q then some h.choose else none

theorem inj_flat {n L : ℕ} (hn : 0 < n) : Function.Injective (flatten (n := n) (L := L)) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ h
  have eq := congrArg List.length h
  change (PRF.funWord f).length = (PRF.funWord g).length at eq
  simp only [PRF.funWord_length] at eq
  have hij : i = j := Fin.ext (by have := Nat.eq_of_mul_eq_mul_left hn eq; omega)
  subst j
  have fg := congrArg (PRF.wordFun (n*(i.val+1))) h
  change PRF.wordFun _ (PRF.funWord f) = PRF.wordFun _ (PRF.funWord g) at fg
  simp only [PRF.wordFun_funWord] at fg
  cases fg; rfl

theorem parse_flat {n L : ℕ} (hn : 0 < n) (v : Blocks n L) :
    parse n L (flatten v) = some v := by
  classical
  unfold parse
  split
  next h => exact congrArg some (inj_flat hn h.choose_spec)
  next h => exact False.elim (h ⟨v,rfl⟩)

def request (n L : ℕ) (w : W) := if w.length ≤ n*L then pad n w else []

theorem comm (n L : ℕ) (hn : 0 < n) (w : W) :
    parse n L (request n L w) = (read (n*L) w).map (padded (L := L) hn) := by
  by_cases h : w.length ≤ n*L
  · let v : Relay.WordLe (n*L) := ⟨w,h⟩
    have flat : flatten (padded (L := L) hn v) = pad n w := by
      change PRF.funWord (PRF.wordFun (n*(w.length/n+1)) (pad n w)) = _
      rw [← pad_len hn w,PRF.funWord_wordFun]
    simpa [request,read,h,flat,v] using parse_flat hn (padded (L := L) hn v)
  · have empty : ¬ ∃ v : Blocks n L, flatten v = [] := by
      rintro ⟨⟨j,g⟩,hg⟩
      have len := congrArg List.length hg
      change (PRF.funWord g).length = 0 at len
      rw [PRF.funWord_length] at len
      exact (Nat.ne_of_gt (Nat.mul_pos hn (Nat.succ_pos _))) len
    simp [request,read,h,parse,empty]

def checked (n L : ℕ) : Prog 6 :=
  .prim (.copy 3 0) ⨾ dropL 3 (n*L) ⨾ .ifBlank 3 (encoder n (n*L)) (.prim (.clear 3))

theorem checked_shape (n L : ℕ) : (checked n L).LoopFree ∧ (checked n L).CoinFree := by
  refine ⟨⟨trivial,lf_dropL ..,(enc_shape ..).1,trivial⟩,?_⟩
  have hd := cf_dropL (3 : Fin 6) (n*L)
  have he := (enc_shape n (n*L)).2
  simpa only [checked,Prog.CoinFree,coinFreeB,Bool.true_and,Bool.and_true,Bool.and_eq_true]
    using And.intro hd he

theorem checked_law (n L T : ℕ) (hn : 0 < n) : clean (checked n L) (request n L) T := by
  intro q _
  have st : (Prim.copy 3 0).apply (initial q) = Function.update (initial q) 3 q := by
    simp [Prim.apply,Inline.layout]
  rw [checked,run_seq,run_prim,st,run_seq,run_dropL,Function.update_self,Function.update_idem,run_ifBlank]
  by_cases h : q.length ≤ n*L
  · have eq : Function.update (initial q) 3 [] = initial q := by
      apply Function.update_eq_self_iff.mpr; rfl
    simpa [List.drop_eq_nil_of_le h,eq,request,h] using clean_pad n (n*L) hn q h
  · have ne : q.drop (n*L) ≠ [] := fun eq => h (List.drop_eq_nil_iff.mp eq)
    simp [ne,request,h,run_prim,Prim.apply]
    funext i
    fin_cases i <;> simp [Inline.layout]

theorem req_len (n L : ℕ) (hn : 0 < n) (q : W) : (request n L q).length ≤ n*L+n := by
  by_cases h : q.length ≤ n*L
  · simpa [request,h] using length_le n (n*L) hn q h
  · simp [request,h]

end Foundations.EncodedPRFPadGame
