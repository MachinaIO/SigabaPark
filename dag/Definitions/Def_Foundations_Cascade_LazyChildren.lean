import Definitions.Def_Foundations_Cascade_Hybrid

/-! # Finite child caches for the cascade hybrid

An early node stores only the child values already requested. The planted node
has a distinct marker, and a later node stores the sampled PRF key. Completing
a child cache is a proof device for comparison with the mixed game.
-/
namespace Foundations.Cascade.LazyChildren
open SigabaNeo Cslib

abbrev Word := List Bool
abbrev Cell := Sum GGM.Table (Option Word)

def randomCell : Cell := .inl []
def plantedCell : Cell := .inr none
def keyedCell (k : Word) : Cell := .inr (some k)

noncomputable def fresh (p : PRF.Params) (i c : ℕ) : PMF Cell :=
  if c=i then PMF.pure plantedCell else if c < i then PMF.pure randomCell
  else (uniformWord p.keyLen).map keyedCell

noncomputable def realization (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word) :
    Cell → PMF (Word → Word)
  | .inl T => (RandomOracle.complete (GGM.dist p.inLen p.keyLen)
      (GGM.cacheOf p.inLen p.keyLen T)).map (funOf p)
  | .inr none => PMF.pure V
  | .inr (some k) => PMF.pure (F k)

noncomputable def read (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word)
    (x : Word) : Cell → PMF (Word × Cell)
  | .inr none => PMF.pure (V x,plantedCell)
  | .inr (some k) => PMF.pure (F k x,keyedCell k)
  | .inl T => match GGM.look T x with
    | some y => PMF.pure (PRF.funWord (PRF.wordFun p.keyLen y),.inl T)
    | none => (uniformWord p.keyLen).map fun y => (y,.inl (T++[(x,y)]))

theorem fresh_law (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word) (i c : ℕ) :
    (fresh p i c).bind (realization p F V) = selAt (selM p F i) i (PMF.pure V) c := by
  by_cases he : c=i
  · simp [fresh,selAt,he,plantedCell,realization]
  by_cases hl : c < i
  · simp only [fresh,he,ite_false,hl,ite_true,PMF.pure_bind,selAt,selM,randomCell,realization,funLaw]
    rw [GGM.cacheOf_nil,RandomOracle.complete_empty]
    congr 1
    exact Probability.PMF.pi_uniformOfFintype
  · simp [fresh,he,hl,selAt,selM,keyLaw,keyedCell,realization,PMF.bind_map,Function.comp_def,PMF.map]

theorem read_law (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word) (x : Word)
    (hx : x.length=p.inLen) (a : Cell) :
    (read p F V x a).bind (fun z => (realization p F V z.2).map (z.1, ·)) =
      (realization p F V a).map (fun f => (f x,f)) := by
  cases a with
  | inr opt => cases opt <;> simp [read,plantedCell,keyedCell,realization,PMF.pure_map]
  | inl T =>
    let v := PRF.wordFun p.inLen x
    have hword : PRF.funWord v = x := by unfold v; rw [← hx]; exact PRF.funWord_wordFun x
    let C := GGM.cacheOf p.inLen p.keyLen T
    let D := GGM.dist p.inLen p.keyLen
    cases h : GGM.look T x with
    | some y =>
      simp only [read,h,realization,PMF.pure_bind,PMF.map_comp]
      apply Probability.PMF.map_congr_on_support
      intro R hR
      have hc : C v=some (PRF.wordFun p.keyLen y) := by simp [C,GGM.cacheOf,hword,h]
      have hh := RandomOracle.complete_agrees D C R hR v _ hc
      change (_,funOf p R)=(PRF.funWord (R v),funOf p R)
      rw [hh]
    | none =>
      have hc : C v=none := by simp [C,GGM.cacheOf,hword,h]
      have H := GGM.answer_step p.inLen p.keyLen C v hc (fun val R => (PRF.funWord val,funOf p R))
      simp only [read,h,realization,PMF.bind_map,PMF.map_comp]
      change (BitString.uniformList p.keyLen).bind _ = _
      rw [BitString.uniformList,PMF.bind_map]
      refine Eq.trans ?_ H
      congr 1
      funext val
      simp only [Function.comp_apply,realization,PMF.map_comp]
      change PMF.map (fun R => (PRF.funWord val,funOf p R)) (RandomOracle.complete D (GGM.cacheOf _ _ (T++[(x,PRF.funWord val)]))) = _
      rw [← hword,GGM.cacheOf_append _ _ T v val (by rwa [hword])]

end Foundations.Cascade.LazyChildren
