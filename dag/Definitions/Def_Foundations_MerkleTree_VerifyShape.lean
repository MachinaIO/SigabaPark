import Definitions.Def_Foundations_MerkleTree_DecodeBranch

/-! # Recognizing every verifier input, including malformed or oversized paths
The preparation examines a bounded prefix. A proper prefix of an oversized
input cannot match any verifier pattern because it is longer than every pattern.
-/
namespace Foundations.MerkleTree.MTV
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTP MTP.Pattern MTQ MTS GlueP GGMHM

def pat (q : Params) (pw : List Bool) (mj : ℕ × ℕ) := tuple [pw.map some,List.replicate mj.1 none,
  (unary (mj.2+1)).map some,List.replicate q.itemLen none,List.replicate q.digestLen none,proofPat q]

def dataOK (q : Params) (l x y : List Bool) (ss : List (List Bool)) (mj : ℕ × ℕ) :=
  l.length = mj.1 ∧ x.length = q.itemLen ∧ y.length = q.digestLen ∧ ss.length = q.depth ∧
  ∀ w ∈ ss, w.length = q.digestLen

def wire (pw l : List Bool) (j : ℕ) (x y : List Bool) (ss : List (List Bool)) :=
  encodeTuple [pw,l,unary (j+1),x,y,encodeTuple ss]

theorem pat_iff (q : Params) (pw : List Bool) (mj : ℕ × ℕ) (w : List Bool) :
    fits (pat q pw mj) w = true ↔ ∃ l x y ss, dataOK q l x y ss mj ∧ w = wire pw l mj.2 x y ss := by
  simp only [pat,tuple,frame_iff,proofPat,wild_iff,literal_iff,sibs_iff,fits,List.isEmpty_iff]
  constructor
  · rintro ⟨_,_,rfl,⟨l,_,hl,⟨_,_,rfl,⟨x,_,hx,⟨y,_,hy,⟨_,_,⟨ss,hs,ht,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨l,x,y,ss,⟨hl,hx,hy,hs,ht⟩,rfl⟩
  · rintro ⟨l,x,y,ss,⟨hl,hx,hy,hs,ht⟩,rfl⟩
    exact ⟨_,_,rfl,⟨_,_,hl,⟨_,_,rfl,⟨_,_,hx,⟨_,_,hy,⟨_,_,⟨_,hs,ht,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def pairs (q : Params) (T : ℕ) := (List.range (T+1)).flatMap fun m => (List.range (2^q.depth)).map (m,·)

theorem mem_pairs (q : Params) (T m j : ℕ) : (m,j) ∈ pairs q T ↔ m ≤ T ∧ j < 2^q.depth := by
  simp [pairs]

def lim (q : Params) (pw : List Bool) (T : ℕ) :=
  2*(pw.length+T+2^q.depth+q.itemLen+q.digestLen+q.depth*(2*q.digestLen+1))+6

theorem pat_len (q : Params) (pw : List Bool) (T : ℕ) (mj : ℕ × ℕ) (h : mj ∈ pairs q T) :
    (pat q pw mj).length ≤ lim q pw T := by
  obtain ⟨m,j⟩ := mj; obtain ⟨hm,hj⟩ := (mem_pairs ..).1 h
  simp [pat,tuple,len_frame,len_proofPat,unary,lim]; omega

theorem fits_len {p : Pat} {w : List Bool} (h : fits p w = true) : p.length = w.length := by
  induction p generalizing w with
  | nil => cases w <;> simp_all [fits]
  | cons a p ih => cases w with
    | nil => simp [fits] at h
    | cons b w => simp [fits] at h; simp [ih h.2]

theorem match_full (q : Params) (pw w : List Bool) (T : ℕ) (mj : ℕ × ℕ) (h : mj ∈ pairs q T) :
    fits (pat q pw mj) (w.take (lim q pw T+1)) = fits (pat q pw mj) w := by
  by_cases hh : w.length ≤ lim q pw T
  · rw [List.take_of_length_le (by omega)]
  · have hsz := pat_len q pw T mj h
    have h1 : fits (pat q pw mj) w ≠ true := fun e => by have := fits_len e; omega
    have h2 : fits (pat q pw mj) (w.take (lim q pw T+1)) ≠ true := fun e => by
      have := fits_len e; rw [List.length_take] at this; omega
    simp_all

def route (q : Params) (pw : List Bool) (Q : ℕ × ℕ → Prog 42) (D : Prog 42) :
    List (ℕ × ℕ) → Prog 42
  | [] => D
  | a::as => probe (pat q pw a) ⨾ .ifBlank 22 (route q pw Q D as) (.prim (.clear 22) ⨾ Q a)

def locate (q : Params) (pw w : List Bool) (as : List (ℕ × ℕ)) :=
  as.find? (fun a => fits (pat q pw a) w)

theorem run_route (q : Params) (pw w : List Bool) (Q : ℕ × ℕ → Prog 42) (D : Prog 42) (as : List (ℕ × ℕ)) :
    run (route q pw Q D as) (inputStore 0 w) =
    run (((locate q pw w as).map Q).getD D) (inputStore 0 w) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [route,run_seq,run_probe _ _ (by simp [inputStore]) (by simp [inputStore]),run_ifBlank]
    have e : Function.update (inputStore (0 : Fin 42) w) 22 [] = inputStore 0 w := by
      apply Function.update_eq_self_iff.mpr; simp [inputStore]
    have e0 : inputStore (0 : Fin 42) w 0 = w := by simp [inputStore]
    rw [e0]
    by_cases h : fits (pat q pw a) w
    · simp [locate,h,run_seq,run_prim,Prim.apply,Function.update_idem,e]
    · simpa [locate,h,e] using ih

theorem lf_route (q : Params) (pw : List Bool) (Q : ℕ × ℕ → Prog 42) (D : Prog 42) (as : List (ℕ × ℕ))
    (hq : ∀ i, (Q i).LoopFree) (hd : D.LoopFree) : (route q pw Q D as).LoopFree := by
  induction as with | nil => exact hd | cons a as ih => exact ⟨⟨trivial,lf_test _,trivial⟩,ih,trivial,hq a⟩

theorem cf_route (q : Params) (pw : List Bool) (Q : ℕ × ℕ → Prog 42) (D : Prog 42) (as : List (ℕ × ℕ))
    (hq : ∀ i, (Q i).CoinFree) (hd : D.CoinFree) : (route q pw Q D as).CoinFree := by
  induction as with
  | nil => exact hd
  | cons a as ih =>
    have hh := cf_test (pat q pw a)
    simp only [Prog.CoinFree] at *; simp [route,probe,Prog.coinFreeB, *]

end Foundations.MerkleTree.MTV
