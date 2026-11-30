import Definitions.Def_Foundations_Cascade_RedLookup

/-! # Testing the prefix-free condition on encoded cascade messages

The comparison consumes the common part of its two scratch tapes. At a
mismatch it clears both. At the end, exactly one nonempty remainder means
that there is a strict prefix, in either direction.
-/
namespace Foundations.Cascade.PrefixTest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM Cslib GlueP

abbrev Word := List Bool
def conflict {α : Type} (a b : List α) : Prop := (a <+: b ∨ b <+: a) ∧ a ≠ b

private theorem enc_append (xs ys : List Word) :
    encodeTuple (xs++ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => simp [encodeTuple_nil]
  | cons x xs ih => simp [encodeTuple_cons,ih,List.append_assoc]

theorem encoded_prefix (xs ys : List Word) :
    encodeTuple xs <+: encodeTuple ys ↔ xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp [encodeTuple_nil]
  | cons a xs ih =>
    cases ys with
    | nil => simp [encodeTuple_cons,encodeTuple_nil,MultiTapeTM.frame]
    | cons b ys =>
      constructor
      · rintro ⟨r,he⟩
        simp only [encodeTuple_cons,List.append_assoc] at he
        obtain ⟨rfl,hr⟩ := frame_append_inj he
        exact List.cons_prefix_cons.mpr ⟨rfl,(ih ys).mp ⟨r,hr⟩⟩
      · rintro ⟨r,hr⟩
        exact ⟨encodeTuple r,by rw [← hr,enc_append]⟩

theorem encoded_conflict (xs ys : List Word) : conflict (encodeTuple xs) (encodeTuple ys) ↔
    PrefixFreePRF.ProperPrefix xs ys ∨ PrefixFreePRF.ProperPrefix ys xs := by
  simp only [conflict,encoded_prefix,ne_eq,encodeTuple_injective.eq_iff,PrefixFreePRF.ProperPrefix]
  tauto

def next (x y : Word) : Word × Word :=
  match x,y with
  | a::u,b::v => if a=b then (u,v) else ([],[])
  | _,_ => (x,y)

theorem next_conflict (x y : Word) : conflict (next x y).1 (next x y).2 ↔ conflict x y := by
  cases x with
  | nil => rfl
  | cons a x =>
    cases y with
    | nil => rfl
    | cons b y =>
      by_cases h : a=b
      · subst b; simp [next,conflict,List.cons_prefix_cons]
      · simp [next,h,conflict,List.cons_prefix_cons,Ne.symm h]

def stepP : Prog 42 :=
  let dropBoth := .prim (.tail 26) ⨾ .prim (.tail 27)
  let clearBoth := .prim (.clear 26) ⨾ .prim (.clear 27)
  .ifBlank 26 (Prog.nop 26) (.ifBlank 27 (Prog.nop 27)
    (.ifBit 26 (.ifBit 27 dropBoth clearBoth) (.ifBit 27 clearBoth dropBoth)))

def view (s : Store 42) (x y : Word) := Function.update (Function.update s 26 x) 27 y

theorem run_step (s : Store 42) (x y : Word) :
    run stepP (view s x y) = view s (next x y).1 (next x y).2 := by
  cases x with
  | nil => simp [stepP,view,run_ifBlank,next]
  | cons a x =>
    cases y with
    | nil => simp [stepP,view,run_ifBlank,next]
    | cons b y =>
      cases a <;> cases b <;> funext i <;>
        by_cases hi : i=26 <;> by_cases hj : i=27 <;>
        simp [stepP,view,next,run_seq,run_ifBlank,run_ifBit,run_prim,Prim.apply,Function.update_apply,hi,hj]

def endP : Prog 42 :=
  .prim (.clear 28) ⨾
    .ifBlank 26 (.ifBlank 27 (Prog.nop 28) (.prim (.snoc 28 true)))
      (.ifBlank 27 (.prim (.snoc 28 true)) (Prog.nop 28))

def scan : ℕ → Prog 42
  | 0 => endP
  | m+1 => stepP ⨾ scan m

def flag (p : Prop) [Decidable p] : Word := if p then [true] else []

open Classical in
theorem run_scan (m : ℕ) (s : Store 42) (x y : Word) (h : min x.length y.length ≤ m) :
    run (scan m) (view s x y) 28 = flag (conflict x y) := by
  classical
  induction m generalizing x y with
  | zero =>
    cases x <;> cases y <;> simp_all [scan,endP,run_seq,run_prim,run_ifBlank,Prim.apply,view,conflict,flag]
  | succ m ih =>
    rw [scan,run_seq,run_step,ih]
    · simp only [flag,next_conflict]
    · cases x with
      | nil => simp [next]
      | cons a x =>
        cases y with
        | nil => simp [next]
        | cons b y =>
          by_cases he : a=b <;> simp_all [next]

theorem scan_lf (m : ℕ) : (scan m).LoopFree := by
  induction m with
  | zero => simp [scan,endP,Prog.LoopFree,Prog.nop]
  | succ m ih => exact ⟨by simp [stepP,Prog.LoopFree,Prog.nop],ih⟩

theorem scan_cf (m : ℕ) : (scan m).CoinFree := by
  induction m with
  | zero => rfl
  | succ m ih => exact EtMR.cf_seq2 (p := stepP) rfl ih

theorem scan_count (m : ℕ) : pcount (scan m) = m*pcount stepP+pcount endP := by
  induction m with
  | zero => simp [scan]
  | succ m ih => simp [scan,pcount,ih,Nat.add_mul]; omega

def body (m : ℕ) : Prog 42 := scan m ⨾ .prim (.copy 41 28)

noncomputable def machine (m : ℕ) := parseM [26,27] (body m) (m+1) (4*m+2)

open Classical in
theorem run_machine (m : ℕ) (x y : Word) (hx : x.length ≤ m) (hy : y.length ≤ m) :
    (machine m).run (encodeTuple [x,y]) = PMF.pure (flag (conflict x y)) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (show (body m).LoopFree from ⟨scan_lf m,trivial⟩)
    (EtMR.cf_seq2 (scan_cf m) rfl) _ _ _ rfl (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro v (rfl|rfl) <;> omega) (by rw [PRFMAC.length_two]; omega)]
  simp only [body,run_seq,run_prim,Prim.apply,Function.update_self]
  let t := ld ([26,27] : List (Fin 42)) [x,y]
  have he : view t x y = t := by
    funext i
    by_cases h : i=26
    · subst i; rfl
    · by_cases j : i=27
      · subst i; rfl
      · simp [view,Function.update_apply,h,j]
  exact congrArg PMF.pure (by simpa only [he] using run_scan m t x y ((Nat.min_le_left ..).trans hx))

theorem cost_machine (m : ℕ) : (machine m).cost ≤
    GGMHM.KM*(4*m+2+2*(8*(m+1)+2)+(m*pcount stepP+pcount endP+1)+2)^2 := by
  apply (cost_parseM_le _ (Q := body m) ⟨scan_lf _,trivial⟩ _ _).trans
  simp [body,pcount,scan_count]

end Foundations.Cascade.PrefixTest
