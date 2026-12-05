import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_NMAC_Pairs

/-! # Checking the raw encoding of variable-length PRF queries on tape -/
namespace Foundations.NMAC.QueryCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM

def bitPair : List Bool → Option (List Bool)
  | true :: _ :: r => some r
  | _ => none

def term : List Bool → Option (List Bool)
  | false :: r => some r
  | _ => none

def frameRest : ℕ → List Bool → Option (List Bool)
  | 0,w => term w
  | n+1,w => (bitPair w).bind (frameRest n)

theorem frameRest_iff (n : ℕ) (q r : List Bool) :
    frameRest n q = some r ↔ ∃ a : List Bool, a.length = n ∧ q = MultiTapeTM.frame a ++ r := by
  induction n generalizing q with
  | zero =>
    simp only [List.length_eq_zero_iff,exists_eq_left',frameRest,frame_nil,List.singleton_append]
    cases q with
    | nil => simp [term]
    | cons b w => cases b <;> simp [term]
  | succ n ih =>
    constructor
    · intro h
      rcases q with _|⟨b,q⟩ <;> try simp [frameRest,bitPair] at h
      cases b <;> try simp [frameRest,bitPair] at h
      rcases q with _|⟨c,q⟩ <;> simp [frameRest,bitPair] at h
      obtain ⟨a,ha,eq⟩ := (ih q).mp h
      exact ⟨c::a,by simp [ha],by simp [eq,frame_cons]⟩
    · rintro ⟨a,ha,rfl⟩
      rcases a with _|⟨b,a⟩ <;> simp at ha
      simp only [frame_cons,List.cons_append,frameRest,bitPair,Option.bind_some]
      exact (ih _).mpr ⟨a,ha,rfl⟩

def valid (n : ℕ) : ℕ → List Bool → Bool
  | 0,q => q.isEmpty
  | m+1,q => if q.isEmpty then true else (frameRest n q).any (valid n m)

theorem valid_iff (n m : ℕ) (q : List Bool) :
    valid n m q = true ↔ ∃ xs : List (List Bool), xs.length ≤ m ∧
      (∀ w ∈ xs, w.length = n) ∧ q = encodeTuple xs := by
  induction m generalizing q with
  | zero => simp [valid,encodeTuple_nil]
  | succ m ih =>
    by_cases hq : q = []
    · subst q
      simp [valid]
      exact ⟨[], by simp,by simp,rfl⟩
    · have hn : q.isEmpty = false := List.isEmpty_eq_false_iff.mpr hq
      rw [valid,hn]
      simp only [Bool.false_eq_true,ite_false,Option.any_eq_true]
      constructor
      · rintro ⟨r,hr,hv⟩
        obtain ⟨x,hx,eq⟩ := (frameRest_iff n q r).mp hr
        obtain ⟨xs,hm,hw,rfl⟩ := (ih r).mp hv
        exact ⟨x::xs,by simp [hm],by simpa using And.intro hx hw,by simpa [encodeTuple_cons] using eq⟩
      · rintro ⟨xs,hm,hw,rfl⟩
        cases xs with
        | nil => exact False.elim (hq rfl)
        | cons x xs =>
          refine ⟨encodeTuple xs,(frameRest_iff ..).mpr ⟨x,hw x (by simp),encodeTuple_cons ..⟩,
            (ih _).mpr ⟨xs,by simpa using hm,fun w h => hw w (by simp [h]),rfl⟩⟩

def accept (p : PrefixFreePRF.Params) (q : List Bool) := valid p.blockLen p.maxBlocks q

theorem accept_eq (p : PrefixFreePRF.Params) (q : List Bool) :
    accept p q = true ↔ ∃ xs, decodeBy PrefixFreePRF.tupleEmb q = some xs ∧ PrefixFreePRF.IsInput p xs := by
  rw [accept,valid_iff]
  unfold decodeBy
  split
  · rename_i h
    have he := Classical.choose_spec h
    change encodeTuple (Classical.choose h) = q at he
    constructor
    · rintro ⟨xs,hl,hw,hq⟩
      have eq := encodeTuple_injective (he.trans hq)
      exact ⟨xs,congrArg some eq,hl,hw⟩
    · rintro ⟨xs,heq,hl,hw⟩
      exact ⟨xs,hl,hw,by rw [← Option.some.inj heq]; exact he.symm⟩
  · rename_i h
    simp only [reduceCtorEq,false_and,exists_false,iff_false]
    rintro ⟨xs,_,_,hq⟩
    exact h ⟨xs,hq.symm⟩

/-- Tape 3 holds the unread suffix. Tape 9 holds the rejection flag. -/
def view (s : Store 42) : Option (List Bool) → Store 42
  | none => Function.update (Function.update s 3 []) 9 [true]
  | some w => Function.update (Function.update s 3 w) 9 []

def rejectP : Prog 42 := .prim (.clear 3) ⨾ .prim (.snoc 9 true)
def pairP : Prog 42 := .ifBlank 9
  (.ifBit 3 (.prim (.tail 3) ⨾ .ifBlank 3 rejectP (.prim (.tail 3))) rejectP) (Prog.nop 9)
def termP : Prog 42 := .ifBlank 9
  (.ifBlank 3 rejectP (.ifBit 3 rejectP (.prim (.tail 3)))) (Prog.nop 9)

private theorem run_pairP (s : Store 42) (w : Option (List Bool)) :
    run pairP (view s w) = view s (w.bind bitPair) := by
  cases w with
  | none => simp [pairP,view,run_ifBlank]
  | some w =>
    rcases w with _|⟨b,w⟩ <;> [skip;cases b <;> cases w]
    all_goals
      funext i
      by_cases h : i=3 <;> by_cases g : i=9 <;>
        simp [pairP,rejectP,view,run_ifBlank,run_ifBit,run_seq,run_prim,Prim.apply,Function.update_apply,bitPair,h,g]

private theorem run_termP (s : Store 42) (w : Option (List Bool)) :
    run termP (view s w) = view s (w.bind term) := by
  cases w with
  | none => simp [termP,view,run_ifBlank]
  | some w =>
    rcases w with _|⟨b,w⟩ <;> [skip;cases b]
    all_goals
      funext i
      by_cases h : i=3 <;> by_cases g : i=9 <;>
        simp [termP,rejectP,view,run_ifBlank,run_ifBit,run_seq,run_prim,Prim.apply,Function.update_apply,term,h,g]

def frameP : ℕ → Prog 42
  | 0 => termP
  | n+1 => pairP ⨾ frameP n

theorem run_frameP (s : Store 42) (n : ℕ) (w : Option (List Bool)) :
    run (frameP n) (view s w) = view s (w.bind (frameRest n)) := by
  induction n generalizing w with
  | zero => exact run_termP s w
  | succ n ih => rw [frameP,run_seq,run_pairP,ih]; cases w <;> simp [frameRest,Option.bind_assoc]

def checkP (n : ℕ) : ℕ → Prog 42
  | 0 => .ifBlank 3 (Prog.nop 3) rejectP
  | m+1 => .ifBlank 3 (Prog.nop 3) (frameP n ⨾ checkP n m)

theorem run_checkP (n m : ℕ) (s : Store 42) (w : Option (List Bool)) :
    run (checkP n m) (view s w) = view s (if w.any (valid n m) then some [] else none) := by
  induction m generalizing w with
  | zero =>
    cases w with
    | none => simp [checkP,run_ifBlank,view]
    | some w => cases w <;> funext i <;> by_cases h : i=3 <;> by_cases g : i=9 <;>
        simp [checkP,run_ifBlank,rejectP,run_seq,run_prim,Prim.apply,view,valid,Function.update_apply,h,g]
  | succ m ih =>
    cases w with
    | none => simp [checkP,run_ifBlank,view]
    | some w =>
      cases w with
      | nil => simp [checkP,run_ifBlank,view,valid]
      | cons b w =>
        rw [checkP,run_ifBlank,if_neg (by simp [view]),run_seq,run_frameP,ih]
        simp [valid]

theorem frame_lf : ∀ n, (frameP n).LoopFree
  | 0 => by exact ⟨⟨⟨trivial,trivial⟩,⟨⟨trivial,trivial⟩,trivial⟩⟩,trivial⟩
  | n+1 => by exact ⟨⟨⟨⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩,⟨trivial,trivial⟩⟩,trivial⟩,frame_lf n⟩

theorem frame_cf : ∀ n, (frameP n).CoinFree
  | 0 => rfl
  | n+1 => EtMR.cf_seq2 (by rfl) (frame_cf n)

theorem check_lf (n : ℕ) : ∀ m, (checkP n m).LoopFree
  | 0 => ⟨trivial,trivial,trivial⟩
  | m+1 => ⟨trivial,frame_lf n,check_lf n m⟩

theorem check_cf (n : ℕ) : ∀ m, (checkP n m).CoinFree
  | 0 => rfl
  | m+1 => by
    have hf := frame_cf n
    have hc := check_cf n m
    simp only [checkP,CoinFree,coinFreeB,Bool.and_eq_true] at *
    exact ⟨rfl,hf,hc⟩

theorem frame_count : ∀ n, pcount (frameP n) = 10*n+9
  | 0 => by rfl
  | n+1 => by simp [frameP,pairP,rejectP,Prog.nop,pcount,frame_count n]; ring

theorem check_count (n : ℕ) : ∀ m, pcount (checkP n m) = m*(10*n+11)+4
  | 0 => by simp [checkP,rejectP,Prog.nop,pcount]
  | m+1 => by simp [checkP,Prog.nop,pcount,check_count n m,frame_count]; ring

end Foundations.NMAC.QueryCheck
