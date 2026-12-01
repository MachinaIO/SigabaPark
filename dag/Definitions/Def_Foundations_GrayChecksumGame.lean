import Definitions.Def_Foundations_GraySeedSwitch

/-! Independent virtual prefix entries and final entries for aligned PMAC messages.
Two distinct messages either differ deterministically at the final block or
give a surjective difference of sums of independent indexed entries. -/
namespace Foundations.GrayChecksumGame
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashIndexedXor HashComposeTrace
abbrev Idx (n L : ℕ) := Fin L × Block n
abbrev Message (n L : ℕ) := (Fin L → Option (Block n)) × Block n
abbrev Port (n L : ℕ) := Sum (Idx n L) (Block n)
noncomputable def digest {n L : ℕ} (f : Idx n L → Block n) (m : Message n L) := m.2+sumHom (positions m.1) f
noncomputable def tag {n L : ℕ} (f : Port n L → Block n) (m : Message n L) :=
  f (.inr (digest (f ∘ Sum.inl) m))
noncomputable def expand {n L : ℕ} : Tree (Message n L) (Block n) → Tree (Port n L) (Block n)
  | .pure b => .pure b
  | .liftBind m k => scan (fun z => .liftBind (.inr z) fun y => expand (k y))
      ((positions m.1).toList.map Sum.inl) m.2
theorem trace {n L : ℕ} (f : Port n L → Block n) (a : Tree (Message n L) (Block n)) :
    (transcript f (expand a)).1=(transcript (tag f) a).1 ∧
      (transcript f (expand a)).2.length≤(L+1)*(transcript (tag f) a).2.length := by
  induction a with
  | pure b => exact ⟨rfl,by change 0≤_*0;simp⟩
  | liftBind m k ih =>
    have h := ih (tag f m)
    rw [expand,scan_law]
    have eq : m.2+(((positions m.1).toList.map Sum.inl).map f).sum=digest (f ∘ Sum.inl) m := by
      simp [digest,sumHom,Function.comp_def]
    rw [eq]
    refine ⟨h.1,?_⟩
    change (_ ++ _ :: (transcript f (expand (k (tag f m)))).2).length ≤ (L+1)*((transcript (tag f) (k (tag f m))).2.length+1)
    simp only [List.length_append,List.length_cons,List.length_map,Finset.length_toList,Nat.mul_add,Nat.mul_one]
    have hlen := position_count m.1
    omega
theorem pair {n L : ℕ} (x y : Message n L) (ne : x≠y) :
    let U := Probability.PMF.uniformOfFintype (Idx n L → Block n)
    prob U (fun f => digest f x=digest f y)≤1/(2:ℝ)^n := by
  classical
  intro U
  by_cases eq : x.1=y.1
  · have hd : x.2≠y.2 := fun h => ne (Prod.ext eq h)
    simp [digest,eq,hd,prob]
  · let d := sumHom (Y:=Block n) (positions x.1)-sumHom (positions y.1)
    have law := Probability.PMF.uniformOfFintype_map_addHom d (onto _ _ (fun h => eq (positions_inj h)))
    have event : {f | digest f x=digest f y}=d ⁻¹' {y.2-x.2} := by
      ext f
      change x.2+sumHom (positions x.1) f=y.2+sumHom (positions y.1) f ↔
        sumHom (positions x.1) f-sumHom (positions y.1) f=y.2-x.2
      abel_nf
      constructor <;> intro h <;> linear_combination h
    unfold prob U
    rw [event,←PMF.toOuterMeasure_map_apply,law,PMF.toOuterMeasure_apply_singleton,
      Probability.PMF.uniformOfFintype_apply]
    simp [one_div,BitString.card]
def tables {n L : ℕ} : ((Idx n L → Block n) × (Block n → Block n)) ≃ (Port n L → Block n) where
  toFun x := Sum.elim x.1 x.2
  invFun f := (f ∘ Sum.inl,f ∘ Sum.inr)
  left_inv _ := rfl
  right_inv f := by funext z;cases z <;> rfl
theorem uniform {n L : ℕ} (a : Tree (Message n L) (Block n)) (Q : ℕ) (cap : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Port n L → Block n)
    let D := Probability.PMF.uniformOfFintype (Message n L → Block n)
    |prob U (fun f => (transcript f (expand a)).1=true)-prob D (fun g => (transcript g a).1=true)| ≤
      (Q.choose 2 : ℝ)/2^n := by
  classical
  intro U D
  let H := Probability.PMF.uniformOfFintype (Idx n L → Block n)
  let V := Probability.PMF.uniformOfFintype (Block n → Block n)
  have gap := HashComposeHybrid.ideal_switch H digest a ((Q.choose 2:ℝ)/2^n) (by positivity) (by
    intro f
    apply (HashComposeSecurity.collision H digest _ pair ((record f a).2.map Prod.fst).toFinset).trans
    rw [mul_one_div];gcongr
    exact (List.toFinset_card_le _).trans (by have h := cap f;rw [←erases f a] at h;exact h))
  dsimp only at gap
  have real : U.map (fun f => (transcript f (expand a)).1) =
      H.bind (fun f => V.map fun g => (transcript (g ∘ digest f) a).1) := by
    unfold U
    rw [←Probability.PMF.uniformOfFintype_map_equiv tables,PMF.map_comp,←Probability.PMF.uniformOfFintype_prod]
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,(trace ..).1]
    rfl
  have score {α : Type} (P : PMF α) (h : α → Bool) : prob (P.map h) (·=true)=prob P (fun x => h x=true) := by
    unfold prob;rw [PMF.toOuterMeasure_map_apply];rfl
  rwa [←score,real,←score D]
end Foundations.GrayChecksumGame
