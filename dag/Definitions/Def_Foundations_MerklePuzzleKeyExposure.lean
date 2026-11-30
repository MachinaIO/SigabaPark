import Definitions.Def_Foundations_MerklePuzzleLocalSymmetry

/-! # Probability of querying the selected ideal key

The transcript includes all public ciphertexts and Bob's reply. Even with
this side information, before a key is queried its label is exchangeable
with all other unqueried labels. This gives a bound for adaptive observers.
-/
namespace Foundations.MerklePuzzleKeyExposure
open MerklePuzzleTranscript MerklePuzzleAdaptive MerklePuzzleSecretView MerklePuzzleLocalSymmetry
open MerklePuzzleGuessBound PermutationDomains Cslib.Probability

variable {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
  [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
variable (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
variable (ask : Public I M → Ask K M)

theorem key_mass (q : ℕ) (v : View K I M) (a b : K) (ha : Miss v a) (hb : Miss v b) :
    let D := PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask q
    D.toOuterMeasure {s | look s=v ∧ s.1.2 (perm j)=a} =
      D.toOuterMeasure {s | look s=v ∧ s.1.2 (perm j)=b} := by
  classical
  intro D look
  let e := Equiv.swap a b
  let f := (rename (M:=M) (I:=I) e).prodCongr (Equiv.refl (I → M))
  have stay (s : Sample K M I) (hs : look s=v) : look (f s)=v := by
    refine (view_fixed e zero label s.2 perm j ask q s.1 ?_).trans hs
    intro z hz
    change z ∈ (look s).2 at hz
    rw [hs] at hz
    exact Equiv.swap_apply_of_ne_of_ne (ha z hz) (hb z hz)
  have rev (s : Sample K M I) : f (f s)=s := by rcases s with ⟨⟨E,keys⟩,secrets⟩; simp [f,rename,e]
  have iff (s : Sample K M I) : look (f s)=v ↔ look s=v :=
    ⟨fun h => rev s ▸ stay (f s) h,stay s⟩
  have law : D.map f=D := PMF.uniformOfFintype_map_equiv f
  conv_rhs => rw [←law,_root_.PMF.toOuterMeasure_map_apply]
  apply congrArg D.toOuterMeasure
  ext s
  change (look s=v ∧ s.1.2 (perm j)=a) ↔ (look (f s)=v ∧ e (s.1.2 (perm j))=b)
  rw [iff,← e.apply_symm_apply b,Equiv.apply_eq_iff_eq]; simp [e]

noncomputable def next (v : View K I M) : K :=
  ((ask v.1 v.2).map Prod.fst).getD (Classical.arbitrary K)

theorem new_key (q : ℕ) :
    let D := PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask q
    ((Fintype.card K-q : ℕ) : ENNReal) *
      D.toOuterMeasure {s | Miss (look s) (next ask (look s)) ∧ s.1.2 (perm j)=next ask (look s)} ≤ 1 := by
  classical
  intro D look
  apply average D look
  intro v
  by_cases att : ∃ s, look s=v
  · obtain ⟨s,hs⟩ := att
    have len : v.2.length≤q := hs ▸ length_log _ _ q
    let unseen := (v.2.map Prod.fst).toFinsetᶜ
    have mem (k : K) : k ∈ unseen ↔ Miss v k := by simp [unseen,Miss]; aesop
    have card : Fintype.card K-q ≤ unseen.card := by
      have h := List.toFinset_card_le (v.2.map Prod.fst)
      simp only [List.length_map] at h
      simp only [unseen,Finset.card_compl]; omega
    by_cases h : Miss v (next ask v)
    · have eq : {s : Sample K M I | look s=v ∧ (Miss (look s) (next ask (look s)) ∧
          s.1.2 (perm j)=next ask (look s))} = {s | look s=v ∧ s.1.2 (perm j)=next ask v} := by
        ext s; by_cases e : look s=v <;> simp [e,h]
      rw [eq]
      refine (mul_le_mul' (Nat.cast_le.mpr card) le_rfl).trans ?_
      exact sum_fibres_le D look (fun s => s.1.2 (perm j)) v unseen _
        (fun b hb => key_mass zero label perm j ask q v _ b h ((mem b).1 hb))
    · have eq : {s : Sample K M I | look s=v ∧ (Miss (look s) (next ask (look s)) ∧
          s.1.2 (perm j)=next ask (look s))}=∅ := by ext s; by_cases e : look s=v <;> simp [e,h]
      rw [eq];simp
  · have eq : {s : Sample K M I | look s=v ∧ (Miss (look s) (next ask (look s)) ∧
        s.1.2 (perm j)=next ask (look s))}=∅ := by ext s; simp [show look s≠v from fun h => att ⟨s,h⟩]
    rw [eq];simp

theorem cumulative (Q : ℕ) :
    let D := PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask Q
    ((Fintype.card K+1-Q : ℕ) : ENNReal) * D.toOuterMeasure {s | ¬Miss (look s) (s.1.2 (perm j))} ≤ Q := by
  classical
  let D := PMF.uniformOfFintype (Sample K M I)
  let look := obs zero label perm j ask
  let bad (q : ℕ) : Set (Sample K M I) := {s | ¬Miss (look q s) (s.1.2 (perm j))}
  change _ * D.toOuterMeasure (bad Q) ≤ Q
  induction Q with
  | zero =>
    have eq : bad 0=∅ := by ext; simp [bad,Miss,look,obs,view,log]
    rw [eq]; simp
  | succ q ih =>
    let new : Set (Sample K M I) := {s | Miss (look q s) (next ask (look q s)) ∧
      s.1.2 (perm j)=next ask (look q s)}
    have sub : bad (q+1) ⊆ bad q ∪ new := by
      intro s hs
      by_cases prev : s ∈ bad q
      · exact Or.inl prev
      right
      have hm : Miss (look q s) (s.1.2 (perm j)) := Classical.not_not.mp prev
      let v := look q s
      have no : ¬Miss (look (q+1) s) (s.1.2 (perm j)) := hs
      have nxt : (look (q+1) s).2 = match ask v.1 v.2 with
        | none => v.2 | some a => step s.1.1 a :: v.2 := rfl
      unfold Miss at no
      rw [nxt] at no
      cases ha : ask v.1 v.2 with
      | none => simp only [ha] at no; exact False.elim (no hm)
      | some a =>
        simp only [ha,List.mem_cons] at no
        have key : (step s.1.1 a).1=a.1 := by rcases a with ⟨k,d,x⟩; cases d <;> rfl
        have eq : s.1.2 (perm j)=a.1 := by
          by_contra diff
          apply no; intro z hz
          rcases hz with rfl|hz
          · exact key ▸ Ne.symm diff
          · exact hm _ hz
        have hv : next ask v=a.1 := by simp [next,ha]
        exact ⟨hv ▸ eq ▸ hm,eq.trans hv.symm⟩
    let N := Fintype.card K-q
    have old : (N : ENNReal)*D.toOuterMeasure (bad q)≤q :=
      (mul_le_mul' (Nat.cast_le.mpr (show N≤Fintype.card K+1-q by dsimp [N];omega)) le_rfl).trans ih
    have fresh := new_key zero label perm j ask q
    have meas := (D.toOuterMeasure.mono sub).trans (MeasureTheory.measure_union_le (μ:=D.toOuterMeasure) (bad q) new)
    rw [show Fintype.card K+1-(q+1)=N by omega,Nat.cast_succ]
    calc
      _ ≤ (N : ENNReal)*(D.toOuterMeasure (bad q)+D.toOuterMeasure new) := mul_le_mul' le_rfl meas
      _ ≤ _ := by rw [mul_add]; exact add_le_add old fresh

end Foundations.MerklePuzzleKeyExposure
