import Definitions.Def_Foundations_GaloisDigest

namespace Foundations.GaloisLengths
open Cslib.Probability.PMF GaloisDigest
variable {F : Type} [Field F]
abbrev Byte := Fin 256
abbrev Block := Fin 16 → Byte
abbrev Length := Fin (2^64)

def padded (block : Block ↪ F) (xs : List Byte) :=
  List.ofFn fun i : Fin ((xs.length+15)/16) =>
    block (fun j => xs[i.val*16+j.val]?.getD 0)

theorem padded_len (block : Block ↪ F) (xs : List Byte) :
    (padded block xs).length = (xs.length+15)/16 := List.length_ofFn

theorem padded_inj (block : Block ↪ F) (xs ys : List Byte) (hl : xs.length = ys.length)
    (he : padded block xs = padded block ys) : xs = ys := by
  apply List.ext_getElem hl
  intro i hi hj
  have ix : i/16 < (xs.length+15)/16 := by omega
  have iy : i/16 < (ys.length+15)/16 := by omega
  have hh := congrArg (fun ws : List F => ws[i/16]?) he
  simp only [padded,List.getElem?_ofFn,ix,iy,dif_pos,Option.some.injEq] at hh
  have eq := congrFun (block.injective hh) (⟨i%16,by omega⟩ : Fin 16)
  simpa [show i/16*16+i%16=i by omega,hi,hj] using eq

structure Input where
  ad : List Byte
  ct : List Byte
  adBound : ad.length < 2^64
  ctBound : ct.length < 2^64

def lengths (x : Input) : Length × Length := (⟨x.ad.length,x.adBound⟩,⟨x.ct.length,x.ctBound⟩)
def body (block : Block ↪ F) (x : Input) := padded block x.ad ++ padded block x.ct
def blocks (x : Input) := (x.ad.length+15)/16 + (x.ct.length+15)/16
theorem body_len (block : Block ↪ F) (x : Input) : (body block x).length = blocks x := by
  simp [body,blocks,padded_len]

theorem distinguish (block : Block ↪ F) (tag : (Length × Length) ↪ F) (x y : Input) (hne : x ≠ y) :
    tag (lengths x) ≠ tag (lengths y) ∨
    ((body block x).length = (body block y).length ∧ body block x ≠ body block y) := by
  by_cases ht : tag (lengths x) = tag (lengths y)
  · have h := tag.injective ht
    have hd : x.ad.length = y.ad.length := congrArg (fun p : Length × Length => p.1.val) h
    have hc : x.ct.length = y.ct.length := congrArg (fun p : Length × Length => p.2.val) h
    right
    refine ⟨by simp [body_len,blocks,hd,hc],?_⟩
    intro eq
    have hl : (padded block x.ad).length = (padded block y.ad).length := by simp [padded_len,hd]
    have e := List.append_inj eq hl
    have e1 := padded_inj block _ _ hd e.1
    have e2 := padded_inj block _ _ hc e.2
    cases x; cases y; simp_all
  · exact Or.inl ht

noncomputable def digest (block : Block ↪ F) (tag : (Length × Length) ↪ F) (k : F) (x : Input) :=
  ghash k (body block x) (tag (lengths x))

theorem probability [Fintype F] [DecidableEq F] (block : Block ↪ F) (tag : (Length × Length) ↪ F)
    (card : Fintype.card F = 2^128) (x y : Input) (hne : x ≠ y) (δ : F) :
    Foundations.prob (uniformOfFintype F) (fun k => digest block tag k x - digest block tag k y = δ) ≤
      ((max (blocks x) (blocks y)+1 : ℕ) : ℝ) / 2^128 := by
  have h := GaloisDigest.count (body block x) (body block y) _ _ δ (distinguish block tag x y hne)
  rw [body_len,body_len] at h
  unfold Foundations.prob
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.toFinset_setOf,card,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

end Foundations.GaloisLengths
