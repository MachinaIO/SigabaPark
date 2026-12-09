import Definitions.Def_Foundations_MaskedChainCollisionGame
import Definitions.Def_Foundations_Impl_MerkleDamgard

/-! # Length-strengthening with the Merkle–Damgård padding block of Figure 8.15 -/
namespace Foundations.MaskedChainPlant
open Foundations.MerkleDamgard
private theorem numBlocks_pos (q : Params) (hℓ : 0 < q.blockLen) (len : ℕ) :
    0 < numBlocks q len := by
  have h := numBlocks_spec q hℓ len
  rcases Nat.eq_zero_or_pos (numBlocks q len) with h0 | h0
  · rw [h0, zero_mul] at h; omega
  · exact h0

private theorem numBlocks_mono (q : Params) {a b : ℕ} (h : a ≤ b) :
    numBlocks q a ≤ numBlocks q b := by
  unfold numBlocks
  exact Nat.div_le_div_right (by omega)

/-! ### The length field and the injectivity of the padding -/

private theorem binEnc_inj {b s s' : ℕ} (hs : s < 2 ^ b) (hs' : s' < 2 ^ b)
    (h : binEnc b s = binEnc b s') : s = s' := by
  unfold binEnc at h
  rw [List.map_inj_left] at h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · exact h i (by simp [hi])
  · have h2 : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem rep_inj : ∀ (z z' : ℕ) (a a' : List Bool),
    List.replicate z false ++ true :: a = List.replicate z' false ++ true :: a' → a = a'
  | 0, 0, a, a', h => by simpa using h
  | _ + 1, 0, a, a', h => by simp [List.replicate_succ] at h
  | 0, _ + 1, a, a', h => by simp [List.replicate_succ] at h
  | z + 1, z' + 1, a, a', h => rep_inj z z' a a' (by simpa [List.replicate_succ] using h)

private theorem pad_inj (q : Params) {M M' : List Bool} (h : pad q M = pad q M') : M = M' := by
  unfold pad padBlock at h
  have h1 : (M ++ [true] ++ List.replicate (numBlocks q M.length * q.blockLen -
        (M.length + 1 + q.lenBits)) false) ++ binEnc q.lenBits (numBlocks q M.length) =
      (M' ++ [true] ++ List.replicate (numBlocks q M'.length * q.blockLen -
        (M'.length + 1 + q.lenBits)) false) ++ binEnc q.lenBits (numBlocks q M'.length) := by
    simpa only [List.append_assoc] using h
  have h2 := List.append_inj_left' h1 (by simp [length_binEnc])
  have h3 := congrArg List.reverse h2
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.cons_append, List.nil_append] at h3
  exact List.reverse_inj.1 (rep_inj _ _ _ _ h3)

private theorem pad_suffix (q : Params) (M : List Bool) :
    (pad q M).reverse.take q.lenBits = (binEnc q.lenBits (numBlocks q M.length)).reverse := by
  unfold pad padBlock
  rw [show M ++ ([true] ++ List.replicate (numBlocks q M.length * q.blockLen -
        (M.length + 1 + q.lenBits)) false ++ binEnc q.lenBits (numBlocks q M.length)) =
      (M ++ [true] ++ List.replicate (numBlocks q M.length * q.blockLen -
        (M.length + 1 + q.lenBits)) false) ++ binEnc q.lenBits (numBlocks q M.length) by
      simp only [List.append_assoc]]
  rw [List.reverse_append]
  exact List.take_left' (by simp [length_binEnc])

abbrev Text (q : Params) := {m : List Bool // m.length ≤ q.maxLen}
def padded (q : Params) (m : Text q) := blocks q (pad q m.val)
def blockAt (q : Params) (m : Text q) (j : ℕ) := (padded q m)[j-1]?.getD []

def strengthening (q : Params) (hq : q.Valid) : Padding (Text q) (List Bool) where
  len m := (padded q m).length
  data := blockAt q
  pos m := by unfold padded; rw [(blocks_pad q hq.1 m.val).2.2]; exact numBlocks_pos q hq.1 _
  final a b hne := by
    intro he
    have step (x : Text q) : (blockAt q x (padded q x).length).reverse.take q.lenBits =
        (binEnc q.lenBits (numBlocks q x.val.length)).reverse := by
      obtain ⟨flat,width,hcount⟩ := blocks_pad q hq.1 x.val
      have hn : (padded q x).length > 0 := hcount ▸ numBlocks_pos q hq.1 _
      let bs := padded q x
      have nbs : bs ≠ [] := by intro hz; change bs.length > 0 at hn; simp_all
      have hh : bs.dropLast ++ [bs.getLast nbs] = bs := List.dropLast_concat_getLast nbs
      have wl := width (bs.getLast nbs) (List.getLast_mem nbs)
      have hget : blockAt q x bs.length = bs.getLast nbs := by
        simp only [blockAt,show padded q x = bs from rfl]
        have hi : bs.length-1 < bs.length := by change bs.length > 0 at hn; omega
        simp [hi,List.getLast_eq_getElem]
      rw [hget,← pad_suffix,← flat]
      change _ = bs.flatten.reverse.take q.lenBits
      conv_rhs => rw [← hh,List.flatten_append,List.flatten_singleton,List.reverse_append,
        List.take_append_of_le_length (by simpa [wl] using hq.2.1)]
    apply hne
    unfold padded
    rw [(blocks_pad q hq.1 a.val).2.2,(blocks_pad q hq.1 b.val).2.2]
    apply binEnc_inj ((numBlocks_mono q a.property).trans_lt hq.2.2.2)
      ((numBlocks_mono q b.property).trans_lt hq.2.2.2)
    apply List.reverse_inj.mp
    rw [←step a,←step b,he]
  inj a b hlen hall := by
    have same : padded q a = padded q b := by
      apply List.ext_getElem hlen
      intro i hi hi'
      simpa [blockAt,hi,hi'] using hall (i+1) (by omega) (by omega)
    apply Subtype.ext
    apply pad_inj q
    exact (blocks_pad q hq.1 a.val).1.symm.trans
      ((congrArg List.flatten same).trans (blocks_pad q hq.1 b.val).1)
end Foundations.MaskedChainPlant
