import Definitions.Def_Foundations_TripleIdealCipherAlignment

/-! Components of a partial cyclic three-layer matching. Without a directed
three-edge path, each component has a unique root and visits each layer at most once. -/
namespace Foundations.TripleIdealCipher.Paths
variable {V E : Type} (src dst : E ↪ V)

def Root (v : V) := ¬ ∃ e, dst e = v

def NoThree := ∀ e f g, dst e = src f → dst f ≠ src g

private noncomputable def prev (v : V) := by
  classical
  exact if h : ∃ e, dst e=v then src h.choose else v

private theorem prev_edge (e : E) : prev src dst (dst e) = src e := by
  classical
  have h : ∃ f, dst f = dst e := ⟨e,rfl⟩
  simp only [prev,dif_pos h,dst.injective h.choose_spec]

private theorem prev_root {v : V} (h : Root dst v) : prev src dst v=v := by
  classical
  simp [prev,show ¬ ∃ e, dst e=v from h]

private theorem left_root (h : NoThree src dst) (e f : E) (he : dst e=src f) :
    Root dst (src e) := by
  rintro ⟨g,hg⟩
  exact h g e f hg he

noncomputable def rootOf (h : NoThree src dst) (v : V) : {r // Root dst r} :=
  ⟨prev src dst (prev src dst v),by
    classical
    by_cases hv : Root dst v
    · simpa [prev_root src dst hv] using hv
    · obtain ⟨e,rfl⟩ := Classical.not_not.mp hv
      rw [prev_edge]
      by_cases he : Root dst (src e)
      · rwa [prev_root src dst he]
      · obtain ⟨f,hf⟩ := Classical.not_not.mp he
        rw [← hf,prev_edge]
        exact left_root src dst h f e hf⟩

theorem same (h : NoThree src dst) (e : E) :
    rootOf src dst h (src e) = rootOf src dst h (dst e) := by
  apply Subtype.ext
  change prev src dst (prev src dst (src e)) = prev src dst (prev src dst (dst e))
  rw [prev_edge]
  by_cases he : Root dst (src e)
  · simp [prev_root src dst he]
  · obtain ⟨f,hf⟩ := Classical.not_not.mp he
    rw [← hf,prev_edge]
    exact prev_root src dst (left_root src dst h f e hf)

private noncomputable def nextV (x : V) := prev dst src x
private theorem next_edge (e : E) : nextV src dst (src e) = dst e := prev_edge dst src e

private theorem distance (h : NoThree src dst) (phase : V → Fin 3)
    (hp : ∀ e, (phase (dst e)).val = ((phase (src e)).val+1)%3) (v : V) :
    ∃ d : ℕ, d < 3 ∧ (nextV src dst)^[d] (rootOf src dst h v).val = v ∧
      (phase v).val = ((phase (rootOf src dst h v).val).val+d)%3 := by
  classical
  by_cases hv : Root dst v
  · exact ⟨0,by decide,by simp [rootOf,prev_root src dst hv],by simp [rootOf,prev_root src dst hv,Nat.mod_eq_of_lt (phase v).isLt]⟩
  · obtain ⟨e,rfl⟩ := Classical.not_not.mp hv
    by_cases he : Root dst (src e)
    · exact ⟨1,by decide,by simp [rootOf,prev_edge,prev_root src dst he,next_edge],
        by simpa [rootOf,prev_edge,prev_root src dst he] using hp e⟩
    · obtain ⟨f,hf⟩ := Classical.not_not.mp he
      refine ⟨2,by decide,?_,?_⟩
      · simp only [rootOf,prev_edge,← hf,Function.iterate_succ_apply',Function.iterate_zero,
          id_eq,next_edge]
        rw [hf,next_edge]
      · simp only [rootOf,prev_edge,← hf]
        have h₁ := hp f
        have h₂ := hp e
        rw [← hf] at h₂
        omega

theorem separate (h : NoThree src dst) (phase : V → Fin 3)
    (hp : ∀ e, (phase (dst e)).val = ((phase (src e)).val+1)%3)
    {v w : V} (hv : phase v=phase w) (hr : rootOf src dst h v = rootOf src dst h w) : v=w := by
  obtain ⟨a,ha,he,hp₁⟩ := distance src dst h phase hp v
  obtain ⟨b,hb,hf,hp₂⟩ := distance src dst h phase hp w
  rw [hr,hv] at hp₁
  have hab : a=b := by omega
  rw [hr,hab] at he
  exact he.symm.trans hf

theorem cover (h : NoThree src dst) (c : {r // Root dst r}) :
    rootOf src dst h c.val = c := by
  apply Subtype.ext
  simp [rootOf,prev_root src dst c.property]

theorem size [Fintype V] [Fintype E] :
    Nat.card V = Nat.card {r // Root dst r} + Nat.card E := by
  classical
  let right : {v // ¬Root dst v} ≃ E := {
    toFun := fun v => (Classical.not_not.mp v.property).choose
    invFun := fun e => ⟨dst e,fun h => h ⟨e,rfl⟩⟩
    left_inv := fun v => Subtype.ext (Classical.not_not.mp v.property).choose_spec
    right_inv := fun e => dst.injective (Classical.not_not.mp (show ¬Root dst (dst e) from fun h => h ⟨e,rfl⟩)).choose_spec }
  have eqv := (Equiv.sumCompl (Root dst)).symm.trans ((Equiv.refl _).sumCongr right)
  simpa [Nat.card_eq_fintype_card,Fintype.card_sum] using Nat.card_congr eqv

end Foundations.TripleIdealCipher.Paths
