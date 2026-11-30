import Definitions.Def_Foundations_Yao_OneShotParse
import Definitions.Def_Foundations_GlueP

/-! Prefix readers for the public shape of an encoded circuit. Tape 0 holds
the unread suffix. Tape 1 is a sticky rejection bit. -/
namespace Foundations.Yao.QueryGrammar
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing

abbrev Word := List Bool
def Good (P : Prog 42) (lang : Word → Prop) :=
  ∀ (s : Store 42) (rest : Word),
    (run P s 1 = [] ∧ run P s 0 = rest) ↔
      s 1 = [] ∧ ∃ pre, lang pre ∧ s 0 = pre ++ rest

def join (A B : Word → Prop) (w : Word) := ∃ u v, A u ∧ B v ∧ w = u++v

theorem seq {P Q : Prog 42} {A B : Word → Prop} (hp : Good P A) (hq : Good Q B) :
    Good (P ⨾ Q) (join A B) := by
  intro s r
  rw [run_seq,hq]
  constructor
  · rintro ⟨hok,v,hv,he⟩
    obtain ⟨hs,u,hu,hu'⟩ := (hp s (v++r)).mp ⟨hok,he⟩
    exact ⟨hs,u++v,⟨u,v,hu,hv,rfl⟩,by simpa [List.append_assoc] using hu'⟩
  · rintro ⟨hs,_,⟨u,v,hu,hv,rfl⟩,he⟩
    obtain ⟨hok,hr⟩ := (hp s (v++r)).mpr ⟨hs,u,hu,by simpa [List.append_assoc] using he⟩
    exact ⟨hok,v,hv,hr⟩

theorem equivLang {P : Prog 42} {A B : Word → Prop} (hp : Good P A) (h : ∀ w, A w ↔ B w) :
    Good P B := by simpa only [Good,← h] using hp

def bad : Prog 42 := .prim (.snoc 1 true)
def pop : Prog 42 := .prim (.tail 0)
def bit (b : Bool) : Prog 42 :=
  .ifBlank 0 bad (if b then .ifBit 0 pop bad else .ifBit 0 bad pop)
def any : Prog 42 := .ifBlank 0 bad pop

theorem read_bit (b : Bool) : Good (bit b) (· = [b]) := by
  intro s r
  cases h : s 0 with
  | nil => simp [bit,run_ifBlank,h,bad,run_prim,Prim.apply]
  | cons a as =>
    cases a <;> cases b <;> simp [bit,run_ifBlank,run_ifBit,h,bad,pop,run_prim,Prim.apply]

theorem read_any : Good any (fun w => ∃ b, w = [b]) := by
  intro s r
  cases h : s 0 with
  | nil => simp [any,run_ifBlank,h,bad,run_prim,Prim.apply]
  | cons a as => cases a <;> simp [any,run_ifBlank,h,pop,run_prim,Prim.apply]

theorem empty : Good (nop (0 : Fin 42)) (· = []) := by simp [Good]

def ones (k : ℕ) := iter (0 : Fin 42) (bit true) k

theorem read_ones (k : ℕ) : Good (ones k) (· = List.replicate k true) := by
  induction k with
  | zero => exact empty
  | succ k ih =>
    apply equivLang (seq (read_bit true) ih)
    intro w
    simp [join,List.replicate_succ]

def count (d : ℕ) : ℕ → Prog 42
  | 0 => bit false
  | m+1 => .ifBit 0 (ones (d+1) ⨾ count d m) (bit false)

def gap (d a : ℕ) : Word := List.replicate (a*(d+1)) true ++ [false]

theorem gap_succ (d a : ℕ) : gap d (a+1) = List.replicate (d+1) true ++ gap d a := by
  simp [gap,Nat.succ_mul,Nat.add_comm (a*(d+1)),List.replicate_add,List.append_assoc]

theorem read_count (d m : ℕ) : Good (count d m) (fun w => ∃ a ≤ m, w = gap d a) := by
  induction m with
  | zero =>
    apply equivLang (read_bit false)
    simp [gap]
  | succ m ih =>
    intro s r
    rw [count,run_ifBit]
    by_cases h : hd (s 0) = true
    · rw [if_pos h,seq (read_ones _) ih]
      constructor
      · rintro ⟨hs,_,⟨_,_,rfl,⟨a,ha,rfl⟩,rfl⟩,he⟩
        exact ⟨hs,_,⟨a+1,by omega,rfl⟩,by simpa [gap_succ] using he⟩
      · rintro ⟨hs,_,⟨a,ha,rfl⟩,he⟩
        cases a with
        | zero => simp [he,gap] at h
        | succ a => exact ⟨hs,_,⟨_,_,rfl,⟨a,by omega,rfl⟩,rfl⟩,by simpa [gap_succ] using he⟩
    · rw [if_neg h,read_bit]
      constructor
      · rintro ⟨hs,_,rfl,he⟩; exact ⟨hs,_,⟨0,by omega,rfl⟩,by simpa [gap] using he⟩
      · rintro ⟨hs,_,⟨a,ha,rfl⟩,he⟩
        cases a with
        | zero => exact ⟨hs,_,rfl,by simpa [gap] using he⟩
        | succ a => simp [he,gap_succ,List.replicate_succ] at h

theorem repeat_read {α : Type} {P : Prog 42} {enc : α → Word} {V : α → Prop}
    (hp : Good P (fun w => ∃ a, V a ∧ w = enc a)) (n : ℕ) :
    Good (iter (0 : Fin 42) P n) (fun w => ∃ xs : List α, xs.length = n ∧
      (∀ a ∈ xs, V a) ∧ w = xs.flatMap enc) := by
  induction n with
  | zero =>
    apply equivLang empty
    simp
  | succ n ih =>
    apply equivLang (seq hp ih)
    intro w
    constructor
    · rintro ⟨_,_,⟨a,ha,rfl⟩,⟨xs,hx,hv,rfl⟩,rfl⟩
      exact ⟨a::xs,by simp [hx],by simpa using And.intro ha hv,rfl⟩
    · rintro ⟨xs,hx,hv,rfl⟩
      obtain ⟨a,xs,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < xs.length)
      exact ⟨_,_,⟨a,hv a (by simp),rfl⟩,⟨xs,by simpa using hx,fun b hb => hv b (by simp [hb]),rfl⟩,rfl⟩

end Foundations.Yao.QueryGrammar
