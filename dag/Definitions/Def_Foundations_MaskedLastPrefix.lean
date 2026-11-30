import Definitions.Def_Foundations_HashComposeMachineSwitch

/-! # Masking the final block of a nonempty message (Section 6.6)
The two message lengths determine which position can expose the mask. -/
namespace Foundations.MaskedLastPrefix
open SigabaNeo Cslib

abbrev Message (X : Type) := List X × X

def encode {X : Type} [Add X] (k : X) (m : Message X) := m.1 ++ [m.2+k]

def related {X : Type} (u v : List X) := u.IsPrefix v ∨ v.IsPrefix u

theorem shorter {X : Type} [AddCommGroup X] (k : X) (u v : Message X)
    (lt : u.1.length < v.1.length) (h : related (encode k u) (encode k v)) :
    k = v.1[u.1.length] - u.2 := by
  have pref : (encode k u).IsPrefix (encode k v) := h.resolve_right (by
    intro hp
    have le := hp.length_le
    simp [encode] at le
    omega)
  have eq := pref.getElem (i:=u.1.length) (by simp [encode])
  simp only [encode,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero,
    List.getElem_append_left lt] at eq
  exact eq_sub_of_add_eq (by simpa [add_comm] using eq)

theorem encode_injective {X : Type} [AddCommGroup X] (k : X) : Function.Injective (encode k) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  change a ++ [x+k] = b ++ [y+k] at h
  have r := congrArg List.reverse h
  simp at r
  exact Prod.ext r.2 r.1

theorem risk {X : Type} [Fintype X] [AddCommGroup X] (u v : Message X) (ne : u≠v) :
    prob (Probability.PMF.uniformOfFintype X) (fun k => related (encode k u) (encode k v))
      ≤ 1/(Fintype.card X : ℝ) := by
  classical
  let U := Probability.PMF.uniformOfFintype X
  have bound (x : X) (inc : ∀ k, related (encode k u) (encode k v) → k=x) :
      prob U (fun k => related (encode k u) (encode k v)) ≤ 1/(Fintype.card X : ℝ) := by
    unfold prob
    apply le_trans (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top U {x})
      (U.toOuterMeasure.mono (show {k | related (encode k u) (encode k v)} ⊆ {x} from inc)))
    rw [PMF.toOuterMeasure_apply_singleton]
    simp [U,Probability.PMF.uniformOfFintype_apply,one_div]
  rcases lt_trichotomy u.1.length v.1.length with h|h|h
  · exact bound _ (fun k => shorter k u v h)
  · apply bound 0
    intro k he
    have len : (encode k u).length = (encode k v).length := by simp [encode,h]
    have eq := he.elim (fun a => a.eq_of_length len) (fun a => (a.eq_of_length len.symm).symm)
    exact (ne (encode_injective k eq)).elim
  · exact bound _ (fun k he => shorter k v u h he.symm)

end Foundations.MaskedLastPrefix
