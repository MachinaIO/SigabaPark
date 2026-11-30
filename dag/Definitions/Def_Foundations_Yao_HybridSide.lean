import Definitions.Def_Foundations_Yao_HybridRowSpec
import Definitions.Def_Foundations_Yao_HybridLayout

/-! A physical row's key, tagged mask override and dropped-row bit, computed
on tapes from a selected wire's permutation, value and comparison flags. -/
namespace Foundations.Yao.HybridSide
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling HybridRow

inductive Source | real | host | ideal deriving DecidableEq
def source (eq lt u active : Bool) : Source :=
  if u == active then .real else if eq then .host else if lt then .ideal else .real

def word (host ideal : List Bool) : Source → List Bool
  | .real => []
  | .host => tag (some host)
  | .ideal => tag (some ideal)

-- 1..4 carry the equality, ordering, permutation and active-value flags;
-- 5..8 carry the two keys and the two already bounded candidate words.
def inputs (eq lt perm active : Bool) (k0 k1 host ideal : List Bool) : Store 42 :=
  GlueP.ld [1,2,3,4,5,6,7,8] [[eq],[lt],[perm],[active],k0,k1,host,ideal]

def choose (l : ℕ) (s : Source) : Prog 42 :=
  match s with
  | .real => .prim (.clear 10) ⨾ .prim (.clear 11)
  | .host => .prim (.snoc 10 true) ⨾ GlueP.mvL 10 7 l ⨾ .prim (.clear 11)
  | .ideal => .prim (.snoc 10 true) ⨾ GlueP.mvL 10 8 l ⨾ .prim (.snoc 11 true)

def inactive (l : ℕ) : Prog 42 := .ifBit 1 (choose l .host) (.ifBit 2 (choose l .ideal) (choose l .real))
def label (l : ℕ) (u : Bool) : Prog 42 :=
  .prim (.copy 9 (if u then 6 else 5)) ⨾
    (if u then .ifBit 4 (choose l .real) (inactive l) else .ifBit 4 (inactive l) (choose l .real))
def program (l : ℕ) (a : Bool) : Prog 42 := .ifBit 3 (label l (!a)) (label l a)

def altWord (src : Source) (host ideal : List Bool) : Option (List Bool) :=
  match src with | .real => none | .host => some host | .ideal => some ideal

theorem word_tag (src : Source) (h i : List Bool) : word h i src = tag (altWord src h i) := by cases src <;> rfl

theorem run_choose (l : ℕ) (s : Store 42) (src : Source) (hh : (s 7).length ≤ l) (hi : (s 8).length ≤ l)
    (h10 : s 10 = []) (h11 : s 11 = []) :
    let t := run (choose l src) s
    t 9 = s 9 ∧ t 10 = word (s 7) (s 8) src ∧ t 11 = (if src = .ideal then [true] else []) := by
  cases src <;> simp [choose,run_seq,run_prim,Prim.apply,word,tag,h10,h11,
    GlueP.run_mvL (by decide : (10 : Fin 42) ≠ 7),GlueP.run_mvL (by decide : (10 : Fin 42) ≠ 8),
    List.take_of_length_le hh,List.take_of_length_le hi]

theorem run_source (l : ℕ) (a eq lt perm active : Bool) (k0 k1 h i : List Bool)
    (hh : h.length ≤ l) (hi : i.length ≤ l) :
    let u := xor a perm
    let src := source eq lt u active
    let t := run (program l a) (inputs eq lt perm active k0 k1 h i)
    t 9 = (if u then k1 else k0) ∧ t 10 = word h i src ∧ t 11 = (if src = .ideal then [true] else []) := by
  let s := inputs eq lt perm active k0 k1 h i
  let u := xor a perm
  let src := source eq lt u active
  let v := Function.update s (9 : Fin 42) (if u then k1 else k0)
  have he : run (program l a) s = run (choose l src) v := by
    cases perm <;> cases a <;> cases active <;> cases eq <;> cases lt <;>
      simp [program,label,run_ifBit,run_seq,run_prim,Prim.apply,s,v,u,inputs,GlueP.ld,GlueP.updApp,inactive,src,source]
  have hv := run_choose l v src (by simpa [v,s,inputs,GlueP.ld,GlueP.updApp] using hh)
    (by simpa [v,s,inputs,GlueP.ld,GlueP.updApp] using hi) (by simp [v,s,inputs,GlueP.ld,GlueP.updApp])
    (by simp [v,s,inputs,GlueP.ld,GlueP.updApp])
  change run (program l a) s 9 = _ ∧ run (program l a) s 10 = _ ∧ run (program l a) s 11 = _
  rw [he]
  have h9 : v 9 = (if u then k1 else k0) := by simp [v]
  have h7 : v 7 = h := by simp [v,s,inputs,GlueP.ld,GlueP.updApp]
  have h8 : v 8 = i := by simp [v,s,inputs,GlueP.ld,GlueP.updApp]
  simpa only [h9,h7,h8] using hv

theorem source_alt {p : Params} {ι κ : ℕ} (v : ℕ → Bool) (j w : ℕ) (u : Bool) (σ : HR p ι κ)
    (h : List Bool → List Bool) (z : List Bool) :
    let src := source (decide (w=j)) (decide (w<j)) u (v w)
    altWord src ((h z).take (κ+1)) (rfW (rfOf σ w) z) = HybridRowSpec.alt v j h σ w u z ∧
      (decide (src = .ideal)) = idl v j w u := by
  by_cases he : w=j
  · subst w; cases u <;> cases hh : v j <;> simp [source,altWord,HybridRowSpec.alt,idl,hh]
  · by_cases hl : w<j <;> cases u <;> cases hh : v w <;> simp [source,altWord,HybridRowSpec.alt,idl,hh,he,hl]

theorem certified (l : ℕ) (a : Bool) : (program l a).LoopFree ∧ (program l a).CoinFree ∧
    pcount (program l a) ≤ 16*l+64 := by
  have h7 := GlueP.cf_mvL (10 : Fin 42) 7 l
  have h8 := GlueP.cf_mvL (10 : Fin 42) 8 l
  have hf (src : Source) : (choose l src).LoopFree := by
    cases src <;> first | exact ⟨trivial,trivial⟩ | exact ⟨trivial,GlueP.lf_mvL ..,trivial⟩
  have hc (src : Source) : (choose l src).CoinFree := by cases src <;> simp_all [choose,Prog.CoinFree,coinFreeB]
  have hl (u : Bool) : (label l u).LoopFree := by
    cases u <;> exact ⟨trivial,by repeat first | exact hf _ | constructor⟩
  refine ⟨⟨hl _,hl _⟩,?_,?_⟩
  · cases a <;> simp_all [program,label,inactive,Prog.CoinFree,coinFreeB]
  · cases a <;> simp [program,label,inactive,choose,pcount,GlueP.pcount_mvL] <;> omega

end Foundations.Yao.HybridSide
