import Definitions.Def_Foundations_CMACRawBridge
import Definitions.Def_Foundations_NonceHistoryTape

/-! # Compare two encoded queries for a prefix conflict on the actual bit tapes -/
namespace Foundations.GuardedPrefixTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open MaskedLastPrefix (related)
abbrev W := List Bool

def heads : Prog 42 :=
  .prim (.clear 15) ⨾ .prim (.snocHead 15 13) ⨾ .prim (.clear 16) ⨾ .prim (.snocHead 16 14) ⨾ .prim (.eq 15 16 17)
def scan : ℕ → Prog 42
  | 0 => putW 41 [true]
  | t+1 => .ifBlank 13 (putW 41 [true]) (.ifBlank 14 (putW 41 [true])
      (heads ⨾ .ifBit 17 (.prim (.tail 13) ⨾ .prim (.tail 14) ⨾ scan t) (putW 41 [false])))

theorem flags (t : ℕ) : (scan t).LoopFree ∧ (scan t).CoinFree := by
  have T := coinFree_putW (41:Fin 42) [true]
  have F := coinFree_putW (41:Fin 42) [false]
  simp only [CoinFree] at T F
  induction t with
  | zero => exact ⟨loopFree_putW ..,T⟩
  | succ t ih =>
    have cf : (scan t).coinFreeB=true := ih.2
    simp [scan,heads,LoopFree,CoinFree,coinFreeB,loopFree_putW,T,F,ih.1,cf]

def used : List (Fin 42) := [13,14,15,16,17,41]

local instance (x y : W) : Decidable (related x y) := inferInstanceAs (Decidable (x.IsPrefix y ∨ y.IsPrefix x))

theorem run (t : ℕ) (s : Store 42) (x y : W) (hx : s 13=x) (hy : s 14=y) (len : min x.length y.length ≤ t) :
    (scan t).run s 41 = [decide (related x y)] ∧ ∀ i ∉ used,(scan t).run s i=s i := by
  have yes (v : Store 42) (a b : W) (ok : related a b) :
      (putW 41 [true]).run v 41=[decide (related a b)] ∧ ∀ i ∉ used,(putW 41 [true]).run v i=v i := by
    refine ⟨by simp [run_putW,ok],?_⟩
    intro i hi;have h : i≠41 := by intro e;subst i;simp [used] at hi
    simp [run_putW,h]
  induction t generalizing s x y with
  | zero =>
    apply yes s x y
    cases x <;> cases y <;> simp_all [related]
  | succ t ih =>
    rw [scan,run_ifBlank,hx]
    cases x with
    | nil => simp only [ite_true];apply yes s _ _;simp [related]
    | cons a x =>
      rw [if_neg (by simp),run_ifBlank,hy]
      cases y with
      | nil => simp only [ite_true];apply yes s _ _;simp [related]
      | cons b y =>
        rw [if_neg (by simp),run_seq,run_ifBit]
        let v := heads.run s
        have va : v 13=a::x := by simp [v,heads,run_prim,Prim.apply,hx]
        have vb : v 14=b::y := by simp [v,heads,run_prim,Prim.apply,hy]
        have he : v 17=[decide (a=b)] := by simp [v,heads,run_prim,Prim.apply,hx,hy]
        have keep (i : Fin 42) (h : i ∉ used) : v i=s i := by
          simp only [used,List.mem_cons,List.mem_nil_iff,or_false,not_or] at h
          simp [v,heads,run_prim,Prim.apply,Function.update_of_ne,h]
        change ((if hd (v 17) then _ else _) : Store 42) 41=_ ∧ ∀ i ∉ used,((if hd (v 17) then _ else _) : Store 42) i=s i
        by_cases eq : a=b
        · subst b
          simp only [he,decide_true,show hd [true]=true from rfl,ite_true,run_seq,run_prim,Prim.apply,va,vb,List.tail_cons,
            Function.update_of_ne (by decide : (14:Fin 42)≠13)]
          simp only [show heads.run s=v from rfl]
          simp only [va,vb,List.tail_cons]
          let u := Function.update (Function.update v 13 x) 14 y
          have h := ih u x y (by simp [u]) (by simp [u]) (by simpa using len)
          refine ⟨?_,?_⟩
          · have rel : related (a::x) (a::y) ↔ related x y := by simp [related,List.cons_prefix_cons]
            simpa only [propext rel] using h.1
          · intro i hi
            change (scan t).run u i=s i
            rw [h.2 i hi]
            have j : i≠13 ∧ i≠14 := by simp only [used,List.mem_cons,List.mem_nil_iff,or_false,not_or] at hi;tauto
            simp [u,j,keep i hi]
        · have nr : ¬related (a::x) (b::y) := by simp [related,List.cons_prefix_cons,eq,Ne.symm eq]
          simp only [he,decide_eq_false eq,show hd [false]=false from rfl,Bool.false_eq_true,ite_false]
          refine ⟨by simp [run_putW,nr],?_⟩
          intro i hi
          have j : i≠41 := by intro e;subst i;simp [used] at hi
          simpa [run_putW,j] using keep i hi

end Foundations.GuardedPrefixTape
