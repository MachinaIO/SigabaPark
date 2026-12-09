import Definitions.Def_Foundations_MerkleTree_HashP

/-! # Exact framed-word patterns
A pattern has fixed bits and single-bit wildcards. Framing a pattern preserves
the encoding grammar at every nesting depth, including the final terminator.
The compiled recognizer has linear program size and inspects the entire word.
-/
namespace Foundations.MerkleTree.MTP.Pattern
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing

abbrev Pat := List (Option Bool)
def fits : Pat → List Bool → Bool
  | [],w => w.isEmpty
  | _::_,[] => false
  | v::p,b::w => (v.isNone || v == some b) && fits p w

def frame : Pat → Pat
  | [] => [some false]
  | a::p => some true :: a :: frame p

def tuple : List Pat → Pat
  | [] => []
  | p::ps => frame p ++ tuple ps

theorem frame_cons (b : Bool) (w : List Bool) :
    MultiTapeTM.frame (b::w) = true :: b :: MultiTapeTM.frame w := rfl

theorem frame_iff (p r : Pat) (x : List Bool) :
    fits (frame p ++ r) x = true ↔ ∃ w t, fits p w = true ∧ fits r t = true ∧ x = MultiTapeTM.frame w ++ t := by
  induction p generalizing x with
  | nil =>
    constructor
    · cases x with
      | nil => simp [frame,fits]
      | cons b x => cases b <;> simp [frame,fits] <;> intro h <;> exact ⟨[],x,rfl,h,rfl⟩
    · rintro ⟨w,t,hw,ht,rfl⟩; cases w with
      | nil => simpa [frame,fits,MultiTapeTM.frame] using ht
      | cons b w => simp [fits] at hw
  | cons a p ih =>
    constructor
    · cases x with
      | nil => simp [frame,fits]
      | cons b x =>
        cases b with
        | false => simp [frame,fits]
        | true =>
          cases x with
          | nil => simp [frame,fits]
          | cons b x =>
            simp only [frame,List.cons_append,fits,Option.isNone_some,Bool.false_or,beq_self_eq_true,
              Bool.true_and,Bool.and_eq_true]
            rintro ⟨hb,h⟩
            obtain ⟨w,t,hw,ht,rfl⟩ := (ih x).1 h
            exact ⟨b::w,t,by simp [fits,hb,hw],ht,rfl⟩
    · rintro ⟨w,t,hw,ht,rfl⟩
      cases w with
      | nil => simp [fits] at hw
      | cons b w =>
        have h := (Bool.and_eq_true_iff.mp hw)
        have h' := (ih _).2 ⟨w,t,h.2,ht,rfl⟩
        simpa [frame,frame_cons,fits,h.1] using h'

theorem wild_iff (n : ℕ) (w : List Bool) : fits (List.replicate n none) w = true ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [fits]
  | succ n ih => cases w <;> simp [List.replicate_succ,fits,ih]

theorem literal_iff (v w : List Bool) : fits (v.map some) w = true ↔ w = v := by
  induction v generalizing w with
  | nil => cases w <;> simp [fits]
  | cons a v ih =>
    cases w with
    | nil => simp [fits]
    | cons b w => cases a <;> cases b <;> simp [fits,ih]

theorem sibs_iff (d n : ℕ) (x : List Bool) :
    fits (tuple (List.replicate d (List.replicate n none))) x = true ↔
    ∃ ws, ws.length = d ∧ (∀ w ∈ ws, w.length = n) ∧ x = encodeTuple ws := by
  induction d generalizing x with
  | zero =>
    cases x <;> simp [tuple,fits,encodeTuple_nil]
  | succ d ih =>
    rw [List.replicate_succ,tuple,frame_iff]
    constructor
    · rintro ⟨w,t,hw,ht,rfl⟩
      obtain ⟨ws,hl,hb,rfl⟩ := (ih t).1 ht
      exact ⟨w::ws,by simp [hl],by simpa using And.intro ((wild_iff ..).1 hw) hb,rfl⟩
    · rintro ⟨ws,hl,hb,rfl⟩; cases ws with
      | nil => simp at hl
      | cons w ws =>
        exact ⟨w,encodeTuple ws,(wild_iff ..).2 (hb w (by simp)),(ih _).2
          ⟨ws,by simpa using hl,fun a ha => hb a (by simp [ha]),rfl⟩,rfl⟩

def test : Pat → Prog 42
  | [] => .ifBlank 21 (.prim (.snoc 22 true)) (nop 21)
  | none::p => .ifBlank 21 (nop 21) (.prim (.tail 21) ⨾ test p)
  | some b::p => .ifBlank 21 (nop 21)
      (if b then .ifBit 21 (.prim (.tail 21) ⨾ test p) (nop 21)
       else .ifBit 21 (nop 21) (.prim (.tail 21) ⨾ test p))

def probe (p : Pat) := .prim (.copy 21 0) ⨾ test p ⨾ .prim (.clear 21)

theorem clean_test (p : Pat) (s : Store 42) :
    Function.update (run (test p) s) 21 [] =
    Function.update (Function.update s 21 []) 22 (if fits p (s 21) then s 22 ++ [true] else s 22) := by
  induction p generalizing s with
  | nil =>
    cases e : s 21 with
    | nil => simp [test,fits,run_ifBlank,e,run_prim,Prim.apply]; funext i; simp [Function.update_apply]; split_ifs <;> simp_all
    | cons b u => simp [test,fits,run_ifBlank,e,run_nop,Function.update_apply]
  | cons v p ih =>
    cases e : s 21 with
    | nil => cases v <;> simp [test,fits,e,run_ifBlank,run_nop,Function.update_apply]
    | cons a u =>
      cases v with
      | none => simp [test,fits,e,run_ifBlank,run_seq,run_prim,Prim.apply,ih,Function.update_apply]
      | some b => cases a <;> cases b <;> simp [test,fits,e,run_ifBlank,run_ifBit,run_seq,
          run_nop,run_prim,Prim.apply,ih,Function.update_apply]

theorem run_probe (p : Pat) (s : Store 42) (h : s 21 = []) (hf : s 22 = []) :
    run (probe p) s = Function.update s 22 (if fits p (s 0) then [true] else []) := by
  simp only [probe,run_seq,run_prim,Prim.apply,clean_test]
  have e : Function.update s 21 [] = s := h ▸ Function.update_eq_self ..
  simp [Function.update_idem,e,hf]

theorem lf_test (p : Pat) : (test p).LoopFree := by
  induction p with
  | nil => exact ⟨trivial,trivial⟩
  | cons v p ih => cases v with
    | none => exact ⟨trivial,trivial,ih⟩
    | some b => cases b <;> simp [test,nop,Prog.LoopFree,ih]

theorem cf_test (p : Pat) : (test p).CoinFree := by
  induction p with
  | nil => rfl
  | cons v p ih => cases v with
    | none => simpa [test,nop,Prog.CoinFree,Prog.coinFreeB] using ih
    | some b => cases b <;> simpa [test,nop,Prog.CoinFree,Prog.coinFreeB] using ih

theorem pc_test (p : Pat) : (test p).pcount ≤ 5*p.length+3 := by
  induction p with
  | nil => decide
  | cons v p ih =>
    cases v with
    | none => simp [test,pcount,nop]; omega
    | some b => cases b <;> simp [test,pcount,nop] <;> omega

theorem len_frame (p : Pat) : (frame p).length = 2*p.length+1 := by
  induction p with | nil => rfl | cons a p ih => simp [frame,ih]; omega

end Foundations.MerkleTree.MTP.Pattern
