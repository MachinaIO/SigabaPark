import Definitions.Def_Foundations_ThresholdSpanSharing

/-! Theorem 22.16. Finite threshold formulas are represented by level,
with unary identity gates available to pad shorter branches. A gate stores
its arity, its threshold minus one, and its children. Each leaf occurrence
receives one scalar row, even when a party occurs at several leaves. -/
namespace Foundations.ThresholdFormulaSharing
open Foundations.PrimeShamir
variable {q : ℕ} [Fact q.Prime] {I : Type}

def Formula (I : Type) : ℕ → Type
  | 0 => I
  | d+1 => Σ m : ℕ, Fin m × (Fin m → Formula I d)

def Leaf : {d : ℕ} → Formula I d → Type
  | 0,_ => Unit
  | _+1,f => Σ i : Fin f.1, Leaf (f.2.2 i)

instance leafFinite : {d : ℕ} → (f : Formula I d) → Fintype (Leaf f)
  | 0,_ => inferInstanceAs (Fintype Unit)
  | _+1,f => by
    letI (i : Fin f.1) := leafFinite (f.2.2 i)
    exact inferInstanceAs (Fintype (Σ i : Fin f.1, Leaf (f.2.2 i)))

def label : {d : ℕ} → (f : Formula I d) → Leaf f → I
  | 0,f,_ => f
  | _+1,f,j => label (f.2.2 j.1) j.2

noncomputable def votes {m : ℕ} (P : Fin m → Prop) : Finset (Fin m) :=
  open scoped Classical in Finset.univ.filter P

noncomputable def accepts (J : Set I) : {d : ℕ} → Formula I d → Prop
  | 0,f => f ∈ J
  | _+1,f => f.2.1.val < (votes (fun i => accepts J (f.2.2 i))).card

def fits (q : ℕ) : {d : ℕ} → Formula I d → Prop
  | 0,_ => True
  | _+1,f => f.1<q ∧ ∀ i, fits q (f.2.2 i)

noncomputable def code : {d : ℕ} → (f : Formula I d) → Submodule (ZMod q) (ZMod q × (Leaf f → ZMod q))
  | 0,_ =>
    { carrier := {v | v.2 ()=v.1}
      zero_mem' := rfl
      add_mem' := fun ha hb => congrArg₂ (·+·) ha hb
      smul_mem' := fun a _ h => congrArg (a * ·) h }
  | _+1,f =>
    { carrier := {v | ∃ p ∈ Polynomial.degreeLT (ZMod q) (f.2.1.val+1),
        p.eval 0=v.1 ∧ ∀ i, (p.eval (point i),fun j => v.2 ⟨i,j⟩) ∈ code (f.2.2 i)}
      zero_mem' := by
        exact ⟨0,Submodule.zero_mem _,by simp, fun i => by simp only [Polynomial.eval_zero]; exact (code (f.2.2 i)).zero_mem⟩
      add_mem' := by
        rintro v w ⟨p,hp,ha,hs⟩ ⟨r,hr,hb,ht⟩
        exact ⟨p+r,Submodule.add_mem _ hp hr,by simp [ha,hb],fun i => by
          simpa [Pi.add_def] using (code (f.2.2 i)).add_mem (hs i) (ht i)⟩
      smul_mem' := by
        rintro a v ⟨p,hp,ha,hs⟩
        exact ⟨a • p,Submodule.smul_mem _ a hp,by simp [ha],fun i => by
          simpa [Pi.smul_def] using (code (f.2.2 i)).smul_mem a (hs i)⟩ }

def blind {d : ℕ} (f : Formula I d) (J : Set I) (a : ZMod q) :=
  ∃ w : Leaf f → ZMod q, (a,w) ∈ code f ∧ ∀ j, label f j ∈ J → w j=0

theorem blind_gate {m : ℕ} (k : Fin m) (hm : m<q) (S : Finset (Fin m)) (a : ZMod q) :
    (∃ p ∈ Polynomial.degreeLT (ZMod q) (k.val+1), p.eval 0=a ∧ ∀ i ∈ S, p.eval (point i)=0) ↔
      a=0 ∨ S.card≤k.val := by
  classical
  let hN := k.isLt
  let par := params (Nat.zero_lt_succ k.val) hN hm
  constructor
  · rintro ⟨p,hp,ha,hs⟩
    by_cases h : S.card≤k.val
    · exact Or.inr h
    · have he : p=0 := Polynomial.eq_of_degrees_lt_of_eval_index_eq _ (v := par.point)
          par.point_injective.injOn ((Polynomial.mem_degreeLT.mp hp).trans_le (by exact_mod_cast Nat.lt_of_not_ge h))
          (by simp) (fun i hi => by simpa [par,params] using hs i hi)
      exact Or.inl (by simpa [he] using ha.symm)
  · rintro (rfl | h)
    · exact ⟨0,Submodule.zero_mem _,by simp,by simp⟩
    · let T := insert (0 : ZMod q) (S.image point)
      let vals := fun x : ZMod q => if x=0 then a else 0
      let p := Lagrange.interpolate T id vals
      have ht : T.card≤k.val+1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans h) 1)
      refine ⟨p,Polynomial.mem_degreeLT.mpr ((Lagrange.degree_interpolate_lt vals Function.injective_id.injOn).trans_le (by exact_mod_cast ht)),?_,?_⟩
      · simpa [p,vals] using Lagrange.eval_interpolate_at_node vals (s := T) Function.injective_id.injOn (show (0 : ZMod q) ∈ T by simp [T])
      · intro i hi
        have hn := par.point_nonzero i
        change point (q := q) i ≠ 0 at hn
        simpa [p,vals,hn] using Lagrange.eval_interpolate_at_node vals (s := T) Function.injective_id.injOn
          (show point i ∈ T by simp [T,Finset.mem_image_of_mem _ hi])

theorem blind_iff (J : Set I) : {d : ℕ} → (f : Formula I d) → fits q f → ∀ a : ZMod q,
    blind f J a ↔ a=0 ∨ ¬accepts J f
  | 0,f,_,a => by
    change (∃ w : Unit → ZMod q, w ()=a ∧ ∀ j : Unit, f ∈ J → w j=0) ↔ _
    constructor
    · rintro ⟨w,h,hw⟩
      by_cases hJ : f ∈ J
      · exact Or.inl (h ▸ hw () hJ)
      · exact Or.inr hJ
    · rintro (rfl | h)
      · exact ⟨fun _ => 0,rfl,by simp⟩
      · exact ⟨fun _ => a,rfl,fun _ hj => (h hj).elim⟩
  | d+1,f,hf,a => by
    classical
    let S := votes (fun i => accepts J (f.2.2 i))
    have hs (i : Fin f.1) : i ∈ S ↔ accepts J (f.2.2 i) := by simp [S,votes]
    change _ ↔ a=0 ∨ ¬ f.2.1.val < S.card
    rw [not_lt,← blind_gate f.2.1 hf.1 S a]
    constructor
    · rintro ⟨w,⟨p,hp,ha,hc⟩,hw⟩
      refine ⟨p,hp,ha,fun i hi => ?_⟩
      have hh := (blind_iff J (f.2.2 i) (hf.2 i) _).mp
        ⟨_,hc i,fun j hj => hw ⟨i,j⟩ hj⟩
      exact hh.resolve_right (not_not_intro (hs i |>.mp hi))
    · rintro ⟨p,hp,ha,hz⟩
      have he (i : Fin f.1) := (blind_iff J (f.2.2 i) (hf.2 i) (p.eval (point i))).mpr
        (or_iff_not_imp_right.mpr (fun h => hz i ((hs i).mpr (Classical.not_not.mp h))))
      choose w hc hw using he
      exact ⟨fun j => w j.1 j.2,⟨p,hp,ha,hc⟩,fun j hj => hw j.1 j.2 hj⟩

theorem leaf_card_gate {d : ℕ} (f : Formula I (d+1)) :
    Fintype.card (Leaf f) = ∑ i, Fintype.card (Leaf (f.2.2 i)) := by
  change Fintype.card (Σ i : Fin f.1, Leaf (f.2.2 i)) = _
  exact Fintype.card_sigma

theorem leaf_pos : {d : ℕ} → (f : Formula I d) → 0<Fintype.card (Leaf f)
  | 0,_ => by change 0 < Fintype.card Unit; simp
  | _+1,f => by
    rw [leaf_card_gate]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨f.2.1,Finset.mem_univ _,leaf_pos _⟩

theorem fits_of_size : {d : ℕ} → (f : Formula I d) → Fintype.card (Leaf f)<q → fits q f
  | 0,_,_ => trivial
  | _+1,f,h => by
    rw [leaf_card_gate] at h
    constructor
    · have he : (∑ i : Fin f.1, 1) ≤ ∑ i, Fintype.card (Leaf (f.2.2 i)) :=
        Finset.sum_le_sum (fun i _ => leaf_pos _)
      exact lt_of_le_of_lt (by simpa using he) h
    · intro i
      exact fits_of_size _ (lt_of_le_of_lt (Finset.single_le_sum (f := fun j => Fintype.card (Leaf (f.2.2 j))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h)

theorem accepts_univ : {d : ℕ} → (f : Formula I d) → accepts Set.univ f
  | 0,_ => Set.mem_univ _
  | _+1,f => by
    classical
    change f.2.1.val < (votes _).card
    have he : votes (fun i => accepts Set.univ (f.2.2 i)) = Finset.univ := by
      ext i
      simp [votes,accepts_univ (f.2.2 i)]
    simpa [he] using f.2.1.isLt

variable {d : ℕ} (f : Formula I d)
abbrev Space := ↥(code (q := q) f)

noncomputable def target : Space (q := q) f →ₗ[ZMod q] ZMod q :=
  (LinearMap.fst _ _ _).comp (code f).subtype

noncomputable def outputs : Space (q := q) f →ₗ[ZMod q] (Leaf f → ZMod q) :=
  (LinearMap.snd _ _ _).comp (code f).subtype

noncomputable def row (j : Leaf f) : Space (q := q) f →ₗ[ZMod q] ZMod q :=
  (LinearMap.proj j).comp (outputs f)

theorem dimension (h : fits q f) : Module.finrank (ZMod q) (Space (q := q) f) ≤ Fintype.card (Leaf f) := by
  have hi : Function.Injective (outputs (q := q) f) := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    rw [Submodule.eq_bot_iff]
    intro v hv
    change v.val.2 = 0 at hv
    have hz : blind f Set.univ v.val.1 := ⟨_,v.property,fun j _ => congrFun hv j⟩
    have hfst := ((blind_iff Set.univ f h _).mp hz).resolve_right (not_not_intro (accepts_univ f))
    exact Subtype.ext (Prod.ext hfst hv)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem recognizes (h : fits q f) (J : Set I) :
    accepts J f ↔ target (q := q) f ∈ Submodule.span (ZMod q)
      (Set.range fun j : {j : Leaf f // label f j ∈ J} => row f j.val) := by
  classical
  constructor
  · intro ha
    apply mem_span_of_iInf_ker_le_ker
    intro v hv
    have hz : blind f J v.val.1 :=
      ⟨_,v.property,fun j hj => ((Submodule.mem_iInf _).mp hv ⟨j,hj⟩ : row f j v=0)⟩
    exact ((blind_iff J f h _).mp hz).resolve_right (not_not_intro ha)
  · intro hm
    by_contra hn
    obtain ⟨w,hw,hz⟩ := (blind_iff J f h (1 : ZMod q)).mpr (Or.inr hn)
    let v : Space (q := q) f := ⟨(1,w),hw⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod q)).mp hm
    have he := congrArg (fun l : Space f →ₗ[ZMod q] ZMod q => l v) hc
    have hj (j : {j : Leaf f // label f j ∈ J}) : row f j.val v=0 := hz j.val j.property
    have ht : target f v=1 := rfl
    simpa [LinearMap.sum_apply,hj,ht] using he

end Foundations.ThresholdFormulaSharing
