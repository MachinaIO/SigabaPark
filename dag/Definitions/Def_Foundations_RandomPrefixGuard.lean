import Definitions.Def_Foundations_HashComposeMachineSwitch

/-! # Prefix-compatible adaptive oracle programs (Theorem 6.9)
Two programs bracket the original output. On the first conflicting query they
return their respective fallback bit without issuing that query. -/
namespace Foundations.RandomPrefixGuard
open Cslib SigabaNeo EncodedPRF

def Bad {M : Type} (r : M → M → Prop) (s : List M) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r x y

noncomputable def guardQuery {M X Y : Type} (r : X → X → Prop) (e : M → X) (b : Bool)
    (s : List M) : Tree M Y → Tree X Y := by
  classical
  exact fun tree => match tree with
    | .pure z => .pure z
    | .liftBind x k => if ∃ y ∈ s, x ≠ y ∧ r (e x) (e y) then .pure b
      else .liftBind (e x) fun v => guardQuery r e b (x::s) (k v)

def conflict {M X Y : Type} (r : X → X → Prop) (e : M → X) (s : List M)
    (g : M → Y) (a : Tree M Y) : Prop := Bad (fun x y => r (e x) (e y)) (s ++ (transcript g a).2)

theorem path {M X Y : Type} (r : X → X → Prop) (sym : Symmetric r) (e : M → X) (b : Bool)
    (g : X → Y) (a : Tree M Y) (s : List M) (clean : ¬ Bad (fun x y => r (e x) (e y)) s) :
    (transcript g (guardQuery r e b s a)).1 =
      (if @decide (conflict r e s (g ∘ e) a) (Classical.propDecidable _) then b else (transcript (g ∘ e) a).1) ∧
    ¬ Bad r (s.map e ++ (transcript g (guardQuery r e b s a)).2) ∧
    (transcript g (guardQuery r e b s a)).2.length ≤ (transcript (g ∘ e) a).2.length := by
  classical
  have image (t : List M) (ht : ¬ Bad (fun x y => r (e x) (e y)) t) : ¬ Bad r (t.map e) := by
    rintro ⟨x,hx,y,hy,ne,rel⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact ht ⟨u,hu,v,hv,fun eq => ne (congrArg e eq),rel⟩
  induction a generalizing s with
  | pure z =>
    change (z = if decide (Bad (fun u v => r (e u) (e v)) (s ++ [])) then b else z) ∧ ¬Bad r (s.map e ++ []) ∧ 0 ≤ 0
    simpa [clean] using image s clean
  | liftBind x k ih =>
    let rest := (transcript (g ∘ e) (k (g (e x)))).2
    have perm (t : List M) : ∀ z, z ∈ s ++ x::t ↔ z ∈ (x::s) ++ t := by
      intro z; simp only [List.mem_append,List.mem_cons]; tauto
    have equiv : conflict r e s (g ∘ e) (.liftBind x k) ↔ conflict r e (x::s) (g ∘ e) (k (g (e x))) := by
      change Bad _ (s ++ x::rest) ↔ Bad _ ((x::s) ++ rest)
      simp only [Bad,perm]
    by_cases h : ∃ y ∈ s, x ≠ y ∧ r (e x) (e y)
    · have hb : conflict r e s (g ∘ e) (.liftBind x k) := by
        obtain ⟨y,hy,ne,hxy⟩ := h
        exact ⟨x,List.mem_append_right _ (List.mem_cons_self ..),y,List.mem_append_left _ hy,ne,hxy⟩
      rw [guardQuery,if_pos h]
      simp only [hb,decide_true,ite_true,Bool.true_eq]
      exact ⟨rfl,by change ¬Bad r (s.map e ++ []); simpa using image s clean,Nat.zero_le _⟩
    · have hc : ¬ Bad (fun x y => r (e x) (e y)) (x::s) := by
        rintro ⟨u,hu,v,hv,ne,rel⟩
        simp only [List.mem_cons] at hu hv
        rcases hu with rfl|hu <;> rcases hv with rfl|hv
        · exact ne rfl
        · exact h ⟨_,hv,ne,rel⟩
        · exact h ⟨_,hu,ne.symm,sym rel⟩
        · exact clean ⟨_,hu,_,hv,ne,rel⟩
      have hi := ih (g (e x)) (x::s) hc
      rw [guardQuery,if_neg h]
      refine ⟨?_,?_,?_⟩
      · simp only [equiv]
        exact hi.1
      · change ¬ Bad r (s.map e ++ e x :: (transcript g (guardQuery r e b (x::s) (k (g (e x))))).2)
        have hp (t : List X) (z : X) : z ∈ s.map e ++ e x :: t ↔ z ∈ (x::s).map e ++ t := by
          simp only [List.map_cons,List.mem_append,List.mem_cons]; tauto
        simpa only [Bad,hp] using hi.2.1
      · exact Nat.succ_le_succ hi.2.2

end Foundations.RandomPrefixGuard
