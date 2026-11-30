import Definitions.Def_Foundations_MerklePuzzleLocalSymmetry
import CslibFrontier.Probability.Product

/-! # Recovery outside the selected-key query event

Boneh–Shoup Protocol 10.1. This bound includes guesses equal to previous
query plaintexts. Until the selected key is queried the only exceptional
values are the marker and public labels. The independence of Alice's
uniform secret bounds even correct guesses of those exceptional values.
-/
namespace Foundations.MerklePuzzleRecovery
open MerklePuzzleTranscript MerklePuzzleAdaptive MerklePuzzleSecretView MerklePuzzleLocalSymmetry
open MerklePuzzleGuessBound PermutationDomains Cslib.Probability

variable {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
  [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]

def known (zero : M) (label : I → M) := insert zero (Finset.univ.image label)

noncomputable def hitFree (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (s : Sample K M I) : Option (View K I M) := by
  classical
  exact if Miss (obs zero label perm j ask Q s) (s.1.2 (perm j)) then some (obs zero label perm j ask Q s) else none

theorem symm_mass (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (v : View K I M) (a b : M)
    (ha : a ∉ known zero label) (hb : b ∉ known zero label) :
    let D := PMF.uniformOfFintype (Sample K M I)
    let look := hitFree zero label perm j ask Q
    D.toOuterMeasure {s | look s=some v ∧ s.2 (perm j)=a} =
      D.toOuterMeasure {s | look s=some v ∧ s.2 (perm j)=b} := by
  classical
  intro D look
  let e := Equiv.swap a b
  let f := change (K:=K) e (perm j)
  have fixed (x : M) (hx : x ∈ known zero label) : e x=x :=
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))
  have stay (s : Sample K M I) (hs : look s=some v) : look (f s)=some v := by
    change (if _ then _ else none) = some v at hs ⊢
    split at hs
    next hm =>
      have eq := same e zero label perm j ask Q s (fixed _ (by simp [known]))
        (fun i => fixed _ (by simp [known])) hm
      dsimp only [f]; rw [eq]; simpa [hm,change] using hs
    next => contradiction
  have rev (s : Sample K M I) : f (f s)=s := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · funext k; ext m
      by_cases h : k=s.1.2 (perm j) <;> simp [f,change,atKey,h,e]
    · funext i
      by_cases h : s.1.2 i=s.1.2 (perm j) <;> simp [f,change,atKey,h,e]
  have iff (s : Sample K M I) : look (f s)=some v ↔ look s=some v :=
    ⟨fun h => rev s ▸ stay (f s) h,stay s⟩
  have law : D.map f=D := PMF.uniformOfFintype_map_equiv f
  conv_rhs => rw [←law,_root_.PMF.toOuterMeasure_map_apply]
  apply congrArg D.toOuterMeasure
  ext s
  change (look s=some v ∧ s.2 (perm j)=a) ↔ (look (f s)=some v ∧ (f s).2 (perm j)=b)
  rw [iff]
  simp only [f,change,atKey,if_pos rfl,Equiv.coe_fn_mk]
  change (_ ∧ _=a) ↔ (_ ∧ e _=b)
  rw [← e.apply_symm_apply b,Equiv.apply_eq_iff_eq]; simp [e]

theorem good_bound (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (guess : View K I M → M) :
    let D := PMF.uniformOfFintype (Sample K M I)
    let look := hitFree zero label perm j ask Q
    ((known zero label)ᶜ.card : ENNReal) * D.toOuterMeasure {s | ∃ v, look s=some v ∧
      guess v ∉ known zero label ∧ s.2 (perm j)=guess v} ≤ 1 := by
  classical
  intro D look
  apply average D look
  intro o
  cases o with
  | none =>
    have eq : {s : Sample K M I | look s=none ∧ ∃ v, look s=some v ∧
        guess v ∉ known zero label ∧ s.2 (perm j)=guess v}=∅ := by
      ext s; by_cases h : look s=none <;> simp [h]
    rw [eq];simp
  | some v =>
    rcases v with ⟨⟨pub,reply⟩,log⟩
    let v : View K I M := ((pub,reply),log)
    by_cases fresh : guess v ∉ known zero label
    · have eq : {s : Sample K M I | look s=some v ∧ ∃ u, look s=some u ∧
          guess u ∉ known zero label ∧ s.2 (perm j)=guess u} =
          {s | look s=some v ∧ s.2 (perm j)=guess v} := by
        ext s; by_cases h : look s=some v <;> simp [h, v, fresh] at *
      rw [eq]
      exact sum_fibres_le D look (fun s => s.2 (perm j)) (some v) (known zero label)ᶜ (guess v)
        (fun b hb => symm_mass zero label perm j ask Q v _ _ fresh (Finset.mem_compl.mp hb))
    · have eq : {s : Sample K M I | look s=some v ∧ ∃ u, look s=some u ∧
          guess u ∉ known zero label ∧ s.2 (perm j)=guess u}=∅ := by
        ext s; by_cases h : look s=some v <;> simp [h, v, fresh] at *
      rw [eq];simp

end Foundations.MerklePuzzleRecovery
