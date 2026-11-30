import Definitions.Def_Foundations_HashComposeSecurity
import Definitions.Def_Foundations_HashExtensionSecurity
import Definitions.Def_Foundations_HashIndexedXor

/-! # One multi-query test for collisions of an extendable PRF
A suffix absent from the entire input family makes all extended messages prefix-free.
One query per message suffices; the ideal test uses independent replies. -/
namespace Foundations.CommonSuffixTest
open Cslib SigabaNeo EncodedPRF HashExtensionBlock
open scoped ENNReal

def alphabet (n : ℕ) : Finset W :=
  Finset.univ.image (PRF.funWord (n := n))

theorem card_alphabet (n : ℕ) : (alphabet n).card = 2^n := by
  rw [alphabet,Finset.card_image_of_injective _ (fun x y eq =>
    (PRF.wordFun_funWord x).symm.trans ((congrArg (PRF.wordFun n) eq).trans (PRF.wordFun_funWord y)))]
  simp

def unused (n : ℕ) (ms : List Msg) := alphabet n \ ms.flatten.toFinset

theorem exists_unused (n L Q : ℕ) (ms : List Msg) (hs : ms.length ≤ Q)
    (hl : ∀ m ∈ ms, m.length ≤ L) (enough : L*Q < 2^n) : (unused n ms).Nonempty := by
  have total : ms.flatten.length ≤ ms.length * L := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have h₁ := hl m (by simp)
      have h₂ := ih (by simp_all; omega) (fun x hx => hl x (by simp [hx]))
      omega
  have bound : ms.flatten.toFinset.card < (alphabet n).card := by
    rw [card_alphabet]
    have le : ms.length * L ≤ L * Q := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right L hs
    exact (List.toFinset_card_le _).trans_lt (total.trans_lt (le.trans_lt enough))
  exact Finset.sdiff_nonempty.mpr (fun h => (not_lt_of_ge (Finset.card_le_card h)) bound)

noncomputable def suffix (n : ℕ) (ms : List Msg) := (unused n ms).toList.headD []

theorem suffix_spec (n L Q : ℕ) (ms : List Msg) (hs : ms.length ≤ Q)
    (hl : ∀ m ∈ ms, m.length ≤ L) (enough : L*Q < 2^n) :
    (suffix n ms).length = n ∧ ∀ m ∈ ms, suffix n ms ∉ m := by
  have hn := exists_unused n L Q ms hs hl enough
  have mem : suffix n ms ∈ unused n ms := by
    rw [← Finset.mem_toList]
    unfold suffix
    cases eq : (unused n ms).toList with
    | nil => have := Finset.toList_eq_nil.mp eq; exact (hn.ne_empty this).elim
    | cons a l => simp
  obtain ⟨inA,out⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp inA
  exact ⟨hx ▸ PRF.funWord_length x, fun m hm ha => out (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨m,hm,ha⟩))⟩

def collect {Y : Type} [DecidableEq Y] : List Msg → List Y → Tree Msg Y
  | [],seen => .pure (decide (¬seen.Nodup))
  | x::xs,seen => .liftBind x (fun y => collect xs (y::seen))

theorem collect_law {Y : Type} [DecidableEq Y] (g : Msg → Y) (xs : List Msg) (seen : List Y) :
    transcript g (collect xs seen) = (decide (¬((xs.map g).reverse ++ seen).Nodup),xs) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    change ((transcript g (collect xs (g x::seen))).1,x::(transcript g (collect xs (g x::seen))).2) = _
    rw [ih]; simp

theorem ideal {Q : ℕ} {Y : Type} [Fintype Y] [AddCommGroup Y] :
    prob (Probability.PMF.uniformOfFintype (Fin Q → Y)) (fun g => ¬Function.Injective g) ≤
      (Q.choose 2 : ℝ) / Fintype.card Y := by
  classical
  let U := Probability.PMF.uniformOfFintype (Fin Q → Y)
  have pair (i j : Fin Q) (hne : i≠j) : prob U (fun g => g i=g j) ≤ 1/(Fintype.card Y:ℝ) := by
    let d : (Fin Q → Y) →+ Y := Pi.evalAddMonoidHom (fun _ : Fin Q => Y) i - Pi.evalAddMonoidHom (fun _ : Fin Q => Y) j
    have ds : Function.Surjective d := fun y => ⟨Pi.single i y,by simp [d,Pi.single_apply,hne,Ne.symm hne]⟩
    have law := Probability.PMF.uniformOfFintype_map_addHom d ds
    have event : {g : Fin Q → Y | g i=g j} = d ⁻¹' {0} := by ext g; simp [d,sub_eq_zero]
    unfold prob U
    rw [event,←PMF.toOuterMeasure_map_apply,law,PMF.toOuterMeasure_apply_singleton,Probability.PMF.uniformOfFintype_apply]
    simp [one_div]
  have h := HashComposeSecurity.collision U (fun g i => g i) _ pair Finset.univ
  simpa [U,div_eq_mul_inv] using h

end Foundations.CommonSuffixTest
