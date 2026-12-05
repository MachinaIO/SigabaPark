import Definitions.Def_Foundations_MaskedChainSchedule

/-! # Searching the second transcript for the collision at a programmed target -/
namespace Foundations.MaskedChainPlant
variable {D M : Type} [AddCommGroup D] [DecidableEq M] [DecidableEq D]
def tag (d : ℕ) (i : ℕ) : Fin (d+1) := ⟨i%(d+1),Nat.mod_lt _ (by omega)⟩
def state {d : ℕ} (h : D × M → D) (k : Key (Fin (d+1)) D) (iv : D) (msg : ℕ → M) (s : ℕ) :=
  fold h k iv (chunk (tag d) msg 0 s)
def inp {d : ℕ} (h : D × M → D) (k : Key (Fin (d+1)) D) (iv : D) (msg : ℕ → M) (j : ℕ) :=
  (k (tag d (level j)) + state h k iv msg (j-1),msg j)

theorem succ_state {d : ℕ} (h : D × M → D) (k : Key (Fin (d+1)) D) (iv : D) (msg : ℕ → M) (s : ℕ) :
    state h k iv msg (s+1) = h (inp h k iv msg (s+1)) := by
  unfold inp state chunk
  rw [← List.range'_append_1,List.map_append,fold_append]
  simp [List.range'_succ,fold,Nat.add_comm]

theorem same_length {d : ℕ} (h : D × M → D) (k : Key (Fin (d+1)) D) (iv : D)
    (m n : ℕ → M) (s : ℕ) (hne : ∃ j, 0<j ∧ j≤s ∧ m j ≠ n j)
    (he : state h k iv m s = state h k iv n s) :
    ∃ j, 0<j ∧ j≤s ∧ inp h k iv m j ≠ inp h k iv n j ∧ h (inp h k iv m j) = h (inp h k iv n j) := by
  induction s with
  | zero => obtain ⟨_,_,_,_⟩ := hne; omega
  | succ s ih =>
    simp only [succ_state] at he
    by_cases hu : inp h k iv m (s+1) = inp h k iv n (s+1)
    · have hm : m (s+1) = n (s+1) := congrArg Prod.snd hu
      have hx : state h k iv m s = state h k iv n s := by
        apply add_left_cancel (a := k (tag d (level (s+1))))
        simpa [inp] using congrArg Prod.fst hu
      obtain ⟨j,hj,hl,hv⟩ := hne
      obtain ⟨a,ha,hs,ne,eq⟩ := ih ⟨j,hj,by by_contra! hh; exact hv ((show j = s+1 by omega) ▸ hm),hv⟩ hx
      exact ⟨a,ha,by omega,ne,eq⟩
    · exact ⟨s+1,by omega,le_rfl,hu,he⟩

/-- A length-strengthened encoding. Unequal lengths give distinct final blocks,
and equal-length encodings determine the message from their block sequence. -/
structure Padding (A M : Type) where
  len : A → ℕ
  data : A → ℕ → M
  pos : ∀ a, 0 < len a
  final : ∀ a b, len a ≠ len b → data a (len a) ≠ data b (len b)
  inj : ∀ a b, len a = len b → (∀ j, 0<j → j≤len a → data a j = data b j) → a=b

def rival {A : Type} {d : ℕ} (P : Padding A M) (h : D × M → D) (k : Key (Fin (d+1)) D)
    (iv : D) (a : A) (u : D × M) :=
  ((List.range' 1 (P.len a)).map (inp h k iv (P.data a))).find? (fun v => decide (u≠v ∧ h u = h v))

theorem finds {A : Type} {d : ℕ} (P : Padding A M) (h : D × M → D) (k : Key (Fin (d+1)) D)
    (iv : D) (a b : A) (ne : a≠b)
    (eq : state h k iv (P.data a) (P.len a) = state h k iv (P.data b) (P.len b)) :
    ∃ j, 0<j ∧ j≤P.len a ∧ (rival P h k iv b (inp h k iv (P.data a) j)).isSome := by
  classical
  have loc : ∃ j, 0<j ∧ j≤P.len a ∧ ∃ l, 0<l ∧ l≤P.len b ∧
      inp h k iv (P.data a) j ≠ inp h k iv (P.data b) l ∧
      h (inp h k iv (P.data a) j) = h (inp h k iv (P.data b) l) := by
    by_cases hl : P.len a = P.len b
    · have diff : ∃ j, 0<j ∧ j≤P.len a ∧ P.data a j ≠ P.data b j := by
        by_contra! ha; exact ne (P.inj a b hl ha)
      obtain ⟨j,hj,hs,hn,hh⟩ := same_length h k iv _ _ _ diff (hl ▸ eq : state h k iv _ (P.len a) = _)
      exact ⟨j,hj,hs,j,hj,by omega,hn,hh⟩
    · have last (x : A) : state h k iv (P.data x) (P.len x) = h (inp h k iv (P.data x) (P.len x)) := by
        have hh := P.pos x
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.len x ≠ 0)
        rw [ht,succ_state]
      exact ⟨_,P.pos a,le_rfl,_,P.pos b,le_rfl,fun e => P.final a b hl (congrArg Prod.snd e),
        (last a).symm.trans (eq.trans (last b))⟩
  obtain ⟨j,hj,hs,l,hl,ht,hn,he⟩ := loc
  refine ⟨j,hj,hs,?_⟩
  simp only [rival,List.isSome_find?,List.any_eq_true,List.mem_map,decide_eq_true_eq]
  exact ⟨_,⟨l,List.mem_range'_1.mpr ⟨by omega,by omega⟩,rfl⟩,hn,he⟩
end Foundations.MaskedChainPlant
