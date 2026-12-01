import Definitions.Def_Foundations_GrayPaddedRisk
import Definitions.Def_Foundations_GrayAlignedMode

/-! Stop before the first padded-final request for the seed. Every oracle call
made by this monitor has a symbolic address distinct from the seed symbol. -/
namespace Foundations.GrayMixedMonitor
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashIndexedXor HashComposeTrace
open GrayChecksumGame (Idx digest)
open GrayPaddedRisk (Mixed key)
open scoped Classical
abbrev Ends (n : ℕ) := {z : Bool × Block n // z ≠ (false,0)}
abbrev Safe (n L : ℕ) := Idx n L ⊕ Ends n
abbrev All (n L : ℕ) := Idx n L ⊕ (Bool × Block n)
def incl {n L : ℕ} : Safe n L ↪ All n L where
  toFun := Sum.map id Subtype.val
  inj' := Sum.map_injective.mpr ⟨Function.injective_id,Subtype.val_injective⟩
noncomputable def stop {n L : ℕ} (b : Bool) : Tree (Mixed n L) (Block n) → Tree (Safe n L) (Block n)
  | .pure y => .pure y
  | .liftBind m k => scan (fun z =>
      if h : (m.val.1,z)=(false,0) then .pure b else
      .liftBind (.inr ⟨_,h⟩) fun y => stop b (k y))
      ((positions m.val.2.1).toList.map Sum.inl) m.val.2.2

def marked {n L : ℕ} (f : Idx n L → Block n) (v : View (Mixed n L) (Block n)) :=
  ∃ m ∈ v.2.map Prod.fst, key f m=(false,0)

theorem trace {n L : ℕ} (f : Idx n L → Block n) (g : Bool × Block n → Block n)
    (h : Safe n L → Block n) (hi : ∀ z,h (.inl z)=f z)
    (he : ∀ z : Ends n,h (.inr z)=g z.val) (b : Bool) (a : Tree (Mixed n L) (Block n)) :
    let v := record (g ∘ key f) a
    (transcript h (stop b a)).1=(if marked f v then b else v.1) ∧
      (transcript h (stop b a)).2.length≤(L+1)*v.2.length := by
  classical
  induction a with
  | pure y => exact ⟨by simp [record,marked];rfl,by change 0≤_;omega⟩
  | liftBind m k ih =>
    dsimp only
    rw [stop,scan_law]
    have ck : m.val.2.2 + (((positions m.val.2.1).toList.map Sum.inl).map h).sum=digest f m.val.2 := by
      simp [digest,sumHom,Function.comp_def,hi]
    rw [ck]
    let d := key f m
    let v := record (g ∘ key f) (k (g d))
    have len := position_count m.val.2.1
    have next : marked f (record (g ∘ key f) (.liftBind m k)) ↔ d=(false,0) ∨ marked f v := by
      simp [marked,record,d,v,Function.comp_def]
    have dk : (m.val.1,digest f m.val.2)=d := rfl
    simp only [dk]
    by_cases eq : d=(false,0)
    · rw [dif_pos eq,if_pos (next.mpr (Or.inl eq))]
      refine ⟨rfl,?_⟩
      change (_ ++ []).length≤(L+1)*(v.2.length+1)
      simp only [List.append_nil,List.length_map,Finset.length_toList,Nat.mul_add,Nat.mul_one];omega
    · rw [dif_neg eq]
      have hh := he ⟨d,eq⟩
      change h (.inr ⟨d,eq⟩)=g d at hh

      have ih' := ih (g d)
      dsimp only at ih'
      have pred : marked f (record (g ∘ key f) (.liftBind m k)) ↔ marked f v := next.trans (or_iff_right eq)
      refine ⟨?_,?_⟩
      · simp only [pred]
        change (transcript h (stop b (k (h (.inr ⟨d,eq⟩))))).1 = if marked f v then b else v.1
        rw [hh]; exact ih'.1
      · change (((positions m.val.2.1).toList.map Sum.inl) ++ (Sum.inr (⟨d,eq⟩ : Ends n)) :: (transcript h (stop b (k (h (.inr ⟨d,eq⟩))))).2).length≤(L+1)*(v.2.length+1)
        rw [hh]
        simp only [List.length_append,List.length_cons,List.length_map,Finset.length_toList,Nat.mul_add,Nat.mul_one]
        have bound : (transcript h (stop b (k (g d)))).2.length≤(L+1)*v.2.length := ih'.2
        omega

def place {n L : ℕ} (last : Fin (2^n)) (hl : L<last.val) : Option (Safe n L) → Fin (2^n) × Block n
  | none => (0,0)
  | some (.inl z) => (GrayAlignedMode.index (hl.trans last.isLt) z.1,z.2)
  | some (.inr z) => (if z.val.1 then last else 0,z.val.2)

def code {n L : ℕ} (last : Fin (2^n)) (hl : L<last.val) : Option (Safe n L) ↪ Fin (2^n) × Block n where
  toFun := place last hl
  inj' := by
    rintro (_ | (x | ⟨⟨c,x⟩,hx⟩)) (_ | (y | ⟨⟨d,y⟩,hy⟩)) eq
    all_goals try cases c
    all_goals try cases d
    all_goals try simp only [place,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at eq
    all_goals try have h := congrArg Fin.val eq.1
    all_goals try simp only [GrayAlignedMode.index,Fin.val_zero] at *
    all_goals first | rfl | omega | exact False.elim (hx (Prod.ext rfl eq.2)) |
      exact False.elim (hy (Prod.ext rfl eq.2.symm)) |
      exact congrArg (fun u => some (Sum.inl u)) (Prod.ext (Fin.ext (by omega)) eq.2) |
      exact congrArg (fun u => some (Sum.inr u)) (Subtype.ext (Prod.ext rfl eq.2))

end Foundations.GrayMixedMonitor
