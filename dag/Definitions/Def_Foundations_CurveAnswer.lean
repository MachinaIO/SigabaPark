import Definitions.Def_Foundations_CurveScalar
import Definitions.Def_Foundations_GlueP_Bounded

/-! # Parsing and testing arbitrary answers to a discrete-log challenge
An incorrectly sized answer maps to the out-of-range sentinel q. The loader
inspects at most one surplus bit. Equality compares the two complete words.
-/
namespace Foundations.CurveAnswer
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot GlueP GGMHM
abbrev Word := List Bool
def width (q : ℕ) := q.log2+1
def value (q : ℕ) (z : Word) := if z.length=width q then val z else q
def normalizer (q : ℕ) : Prog 42 :=
  let bad := putW 41 (toBits (width q) q)
  .prim (.copy 1 0) ⨾ mvL 2 0 q.log2 ⨾ .ifBlank 0 bad
    (.prim (.tail 0) ⨾ .ifBlank 0 (.prim (.copy 41 1)) bad)
theorem flags (q : ℕ) : (normalizer q).LoopFree ∧ (normalizer q).CoinFree := by
  have cf := cf_mvL (2:Fin 42) 0 q.log2
  have f2 := coinFree_putW (41:Fin 42) (toBits (width q) q)
  simp only [CoinFree] at *
  simp [normalizer,LoopFree,coinFreeB,loopFree_putW,lf_mvL,cf,f2]
noncomputable def clean (q : ℕ) : Stage :=
  ⟨boundedM (normalizer q) (width q),_,cost_boundedM_le _ (flags q).1 _⟩

theorem normalize (q : ℕ) (z : Word) : (clean q).M.run z = PMF.pure (toBits (width q) (value q z)) := by
  let x := z.take (width q+1)
  have lx : x.length=min (width q+1) z.length := List.length_take
  have short : x.drop q.log2=[] ↔ z.length<width q := by
    rw [List.drop_eq_nil_iff,lx];unfold width;omega
  have last : (x.drop q.log2).tail=[] ↔ z.length≤width q := by
    rw [←List.drop_one,List.drop_drop,List.drop_eq_nil_iff,lx];unfold width;omega
  rw [clean,run_boundedM _ (flags q).1 (flags q).2]
  change PMF.pure (run (normalizer q) (inputStore 0 x) 41) = _
  simp only [normalizer,run_seq,run_prim,Prim.apply,run_putW,run_mvL (by decide : (2:Fin 42)≠0),run_ifBlank]
  rcases lt_trichotomy z.length (width q) with h|h|h
  · simp [inputStore,Function.update_apply,short.mpr h,value,ne_of_lt h]
  · have eq : x = z := List.take_of_length_le (by omega)
    have rep : toBits (width q) (val z)=z := h ▸ toBits_val z
    simp [inputStore,h,value,rep,eq,show ¬width q≤q.log2 by simp [width],show width q≤q.log2+1 from le_rfl]
  · have long : ¬x.length≤q.log2+1 := by dsimp [width] at lx h;omega
    simp [inputStore,short,last,not_lt.mpr h.le,not_le.mpr h,value,ne_of_gt h,long]

theorem val_bound (q : ℕ) (z : Word) : value q z<2^(width q) := by
  unfold value
  split_ifs with h
  · rw [←h];exact val_lt _
  · exact Nat.lt_log2_self
theorem matching (q : ℕ) (z : Word) (a : ℕ) (ha : a<q) :
    value q z=a ↔ z=toBits (width q) a := by
  by_cases hz : z.length=width q
  · rw [value,if_pos hz]
    exact ⟨fun h => RSATDF.InvModP.word_eq hz h,fun h => h ▸ ModArith.toBits_lt_val (ha.trans Nat.lt_log2_self)⟩
  · simp only [value,if_neg hz]
    constructor
    · omega
    · intro h;have := congrArg List.length h; simp [hz] at *

noncomputable def eqStage (L : ℕ) : Stage :=
  let N := 4*L+2
  let p : Prog 42 := .prim (.eq 1 2 41)
  ⟨parseM [1,2] p N N,KM*(50*N+50)^2,by
    apply (cost_parseM_le [1,2] (show p.LoopFree from trivial) N N).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [p,pcount];omega⟩
theorem compare (L : ℕ) (a b : Word) (h : a.length=L) (k : b.length=L) :
    (eqStage L).M.run (encodeTuple [a,b])=PMF.pure [decide (a=b)] := by
  rw [eqStage,run_parseM [1,2] (by unfold Reserved;decide) (.prim (.eq 1 2 41)) trivial (by rfl) _ _ [a,b] rfl
    (by simp_all;omega) (by simp [encodeTuple_cons,encodeTuple_nil,h,k];omega)]
  simp [run_prim,Prim.apply,ld,updApp]

end Foundations.CurveAnswer
