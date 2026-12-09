import Definitions.Def_Foundations_ThresholdDecMask

/-! # Mask a supported sharing for the adaptive threshold CCA hybrid -/
namespace Foundations.ThresholdDecMask
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP
open GenericThresholdSig (Word)
open GenericThresholdSig.IndexScan (indices enc)
open GenericThresholdDecC (FixedWidth)
open Threshold (share IsIndexSet)

noncomputable def machine (n k r B : ℕ) := parseM [20,2] (code k r (indices n)) (B+1) (4*B+2)

noncomputable def masked (n k r : ℕ) (L : Finset ℕ) (w : Word) :=
  encodeTuple (List.ofFn (fun i : Fin n => GenericThresholdDecC.Hybrid.component k r L (i+1) (share n w (i+1))))

theorem mask_run (n k r B t : ℕ) (L : Finset ℕ) (w : Word) (hL : IsIndexSet n t L)
    (hset : (encFinset L).length≤B) (hword : w.length≤B)
    (width : ∃ xs : List Word,xs.length=n ∧ encodeTuple xs=w ∧ ∀ x ∈ xs,x.length=k) :
    (machine n k r B).run (encodeTuple [encFinset L,w]) = PMF.pure (masked n k r L w) := by
  obtain ⟨xs,hlen,rfl,hwidth⟩ := width
  let f := share n (encodeTuple xs)
  have fe (i : Fin n) : f (i+1)=xs[i.val]'(by omega) := by
    dsimp [f,share]
    rw [show decodeTuple n (encodeTuple xs)=xs from hlen ▸ decodeTuple_encodeTuple xs]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : i.val<xs.length)]
  have order : indices n=List.ofFn (fun i : Fin n => i.val+1) := GenericThresholdDecC.KeyAverage.sorted_servers n
  have vec : (indices n).map f = xs := by
    rw [order,List.map_ofFn]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi';simp [Function.comp_def,fe]
  let js := L.sort (· ≤ ·)
  have sub : js.Sublist (indices n) := List.sublist_of_subperm_of_pairwise
    ((Finset.sort_nodup L (· ≤ ·)).subperm (by intro i hi;simp [indices];exact Finset.mem_Icc.mp (hL.1 (by simpa [js] using hi))))
    (Finset.pairwise_sort L _) (Finset.pairwise_sort ..)
  have h := code_run (fun _ => []) (by simp) k r L f (indices n) js sub (Finset.sort_nodup ..)
    (by intro i _;simp [js]) (by intro i hi;exact (hwidth _ (vec ▸ List.mem_map_of_mem hi)).le) []
  rw [vec] at h
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro v hv;simp at hv;rcases hv with rfl|rfl <;> omega) (by simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)]
  have init : ld [20,2] [encFinset L,encodeTuple xs]=env (fun _ => []) (enc js) (encodeTuple xs) [] := by
    funext i
    by_cases i=20 <;> by_cases i=2 <;> by_cases i=41 <;> simp_all [ld,updApp,env,encFinset,js,enc,Function.update_apply]
  rw [init,h,order,List.map_ofFn]
  rfl

theorem mask_cost (n k r B : ℕ) :
    (machine n k r B).cost≤KM*(30*(B+1)+n*(40*(n+k+1))+4)^2 := by
  have h := count k r n (indices n) (by intro i hi;exact (Finset.mem_Icc.mp (by simpa [indices] using hi)).2)
  have len : (indices n).length=n := by simp [indices]
  rw [len] at h
  apply (cost_parseM_le [20,2] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp;omega

end Foundations.ThresholdDecMask
