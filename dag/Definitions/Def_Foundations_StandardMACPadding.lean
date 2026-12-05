import Definitions.Def_Foundations_TruncatedCBC
import Definitions.Def_Foundations_DualMaskPrefixGame

/-! # Concrete block representations for ANSI and CMAC padding
ANSI's injective encoding adds a full padding block on alignment. CMAC's
separate final-block classes avoid that expansion, including the empty word. -/
namespace Foundations.StandardMACPadding
open SigabaNeo Cslib EncodedPRF CBCFreshSchedule PrefixCBCExpansion SigabaNeo.Tape

def split {n L : ℕ} (v : Blocks n L) : Input n (L+1) :=
  ⟨⟨v.1.val+1,by omega⟩,fun j i => v.2 ⟨n*j.val+i.val,by
    have hj : j.val < v.1.val+1 := j.isLt
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at this; omega⟩⟩

theorem split_inj {n L : ℕ} (hn : 0 < n) : Function.Injective (split (n:=n) (L:=L)) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ he
  have h : i=j := Fin.ext (by have := congrArg (fun z => z.1.val) he; simpa [split] using this)
  subst j
  apply congrArg (Sigma.mk i)
  funext a
  have eq := (Sigma.mk.inj_iff.mp he).2
  have eq' := eq_of_heq eq
  let j : Fin (i.val+1) := ⟨a.val/n,by
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    simpa [Nat.mul_comm] using a.isLt⟩
  let k : Fin n := ⟨a.val%n,Nat.mod_lt _ hn⟩
  have ev := congrFun (congrFun eq' j) k
  have hi : n*j.val+k.val=a.val := by simpa [j,k,Nat.add_comm] using Nat.mod_add_div a.val n
  simpa [split,hi] using ev

def ansi (n L : ℕ) (hn : 0<n) : Relay.WordLe (n*L) ↪ Input n (L+1) :=
  (padded (L:=L) hn).trans ⟨split,split_inj hn⟩

abbrev Final (n : ℕ) := Block n ⊕ {u : List Bool // u.length < n}
abbrev Parts (n : ℕ) := List (Block n) × Final n

def classes {n : ℕ} (hn : 0<n) : Parts n → DualFinalMask.Msg (Block n)
  | (headBlocks,.inl last) => (true,headBlocks,last)
  | (headBlocks,.inr last) => (false,headBlocks,PRF.wordFun n (pad n last.val))

theorem classes_inj {n : ℕ} (hn : 0<n) : Function.Injective (classes hn) := by
  rintro ⟨a,x|x⟩ ⟨b,y|y⟩ h <;> simp only [classes,Prod.mk.injEq,Bool.true_eq_false,Bool.false_eq_true,
    false_and,true_and] at h
  · obtain ⟨rfl,rfl⟩ := h; rfl
  · obtain ⟨rfl,eq⟩ := h
    have raw := congrArg PRF.funWord eq
    have len (v : {u : List Bool // u.length<n}) : (pad n v.val).length = n := by
      simp [pad_len hn,Nat.div_eq_of_lt v.property]
    have undo (v : {u : List Bool // u.length<n}) : PRF.funWord (PRF.wordFun n (pad n v.val)) = pad n v.val := by
      have aux (m : ℕ) (hm : m=(pad n v.val).length) : PRF.funWord (PRF.wordFun m (pad n v.val)) = pad n v.val := by
        subst m; exact PRF.funWord_wordFun _
      exact aux n (len v).symm
    rw [undo x,undo y] at raw
    have sub := congrArg Prog.unpad raw
    have xy : x=y := Subtype.ext (by simpa [unpad_pad hn] using sub)
    subst y; rfl

end Foundations.StandardMACPadding
