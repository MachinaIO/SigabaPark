import Definitions.Def_Foundations_HashIndexedXor
import Definitions.Def_Foundations_RandomPrefixRisk
import Definitions.Def_Foundations_FinalBlockMaskTape

/-! # Prefix conflicts for the two final-block classes of CMAC
The full and padded classes use independent uniform masks. Distinct messages
in the same class use the same mask; distinct classes may even have identical
unmasked block lists. -/
namespace Foundations.DualFinalMask
open SigabaNeo Cslib MaskedLastPrefix

abbrev Msg (X : Type) := Bool × Message X

def key {X : Type} (k : Bool → X) (m : Msg X) := k m.1

def enc {X : Type} [Add X] (k : Bool → X) (m : Msg X) := encode (key k m) m.2

theorem shorter {X : Type} [AddCommGroup X] (u v : Message X) (a b : X)
    (lt : u.1.length < v.1.length) (h : related (encode a u) (encode b v)) :
    a = v.1[u.1.length] - u.2 := by
  have pref : (encode a u).IsPrefix (encode b v) := h.resolve_right (by
    intro hp; have le := hp.length_le; simp [encode] at le;omega)
  have eq := pref.getElem (i:=u.1.length) (by simp [encode])
  simp only [encode,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero,
    List.getElem_append_left lt] at eq
  exact eq_sub_of_add_eq (by simpa [add_comm] using eq)

theorem bound {X : Type} [Fintype X] [AddCommGroup X] (u v : Msg X) (ne : u≠v) :
    prob (Probability.PMF.uniformOfFintype (Bool → X)) (fun k => related (enc k u) (enc k v))
      ≤ 1/(Fintype.card X : ℝ) := by
  classical
  let U := Probability.PMF.uniformOfFintype (Bool → X)
  let V := Probability.PMF.uniformOfFintype X
  have mass (d : (Bool → X) →+ X) (onto : Function.Surjective d) (x : X)
      (inc : ∀ k, related (enc k u) (enc k v) → d k=x) :
      prob U (fun k => related (enc k u) (enc k v)) ≤ 1/(Fintype.card X : ℝ) := by
    have h := Probability.PMF.uniformOfFintype_map_addHom d onto
    unfold prob
    apply le_trans (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top U (d ⁻¹' {x}))
      (U.toOuterMeasure.mono (show {k | related (enc k u) (enc k v)} ⊆ d ⁻¹' {x} from inc)))
    rw [← PMF.toOuterMeasure_map_apply]
    change ((((Probability.PMF.uniformOfFintype (Bool → X)).map d).toOuterMeasure {x}).toReal) ≤ _
    rw [h,PMF.toOuterMeasure_apply_singleton];simp [one_div]
  let proj := fun (c : Bool) => Pi.evalAddMonoidHom (fun _ : Bool => X) c
  have sur (c : Bool) : Function.Surjective (proj c) := fun x => ⟨fun _ => x,rfl⟩
  rcases lt_trichotomy u.2.1.length v.2.1.length with lt|len|gt
  · exact mass (proj u.1) (sur _) _ (fun k => shorter _ _ _ _ lt)
  · by_cases same : u.1=v.1
    · apply mass (proj u.1) (sur _) 0
      intro k h
      have l : (enc k u).length=(enc k v).length := by simp [enc,encode,len]
      have eq := h.elim (fun t => t.eq_of_length l) (fun t => (t.eq_of_length l.symm).symm)
      have he : u.2=v.2 := encode_injective (k v.1) (by simpa [enc,key,same] using eq)
      exact (ne (Prod.ext same he)).elim
    · let d := proj u.1 - proj v.1
      have ds : Function.Surjective d := fun x => ⟨Pi.single u.1 x,by simp [d,proj,Pi.single_apply,same,Ne.symm same]⟩
      apply mass d ds (v.2.2-u.2.2)
      intro k h
      have l : (enc k u).length=(enc k v).length := by simp [enc,encode,len]
      have eq := h.elim (fun t => t.eq_of_length l) (fun t => (t.eq_of_length l.symm).symm)
      have last := congrArg List.reverse eq
      simp [enc,key,encode] at last
      change k u.1 - k v.1 = _
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm,add_left_comm,add_assoc] using last.1)
  · exact mass (proj v.1) (sur _) _ (fun k h => shorter _ _ _ _ gt h.symm)

end Foundations.DualFinalMask
