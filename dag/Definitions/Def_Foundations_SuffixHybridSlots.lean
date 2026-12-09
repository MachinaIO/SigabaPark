import Definitions.Def_Foundations_CommonSuffixMachine
import Definitions.Def_Foundations_Cascade_Hybrid

/-! # Cascade hybrid positions for a scheduled suffix tester (Corollary 7.5)
The number of live node samplers is bounded by the schedule length. Scanning
packets, comparing answers and other machine instructions consume no positions.
-/ 
namespace Foundations.SuffixHybridSlots
open SigabaNeo Cslib Cascade
abbrev W := List Bool
theorem agree {β : Type} (p : PrefixFreePRF.Params) (m t : ℕ) (ans : β → List W → W)
    (s s' : ℕ → PMF β) (N : ℕ) (law : ∀ j<N,s j=s' j) (xs : List W) (out : ℕ)
    (C : Machine) (size : xs.length≤N) :
    nodeOut p m t s ans (FixedScheduleMachine.scan xs out C)=
      nodeOut p m t s' ans (FixedScheduleMachine.scan xs out C) := by
  let O := pfW p (nodeI p.outLen m t s ans)
  let V := pfW p (nodeI p.outLen m t s' ans)
  have answers (ys : List W) (st : PfTab × NTab β) (room : st.2.length+ys.length≤N) :
      FixedScheduleMachine.answers O out ys st=FixedScheduleMachine.answers V out ys st := by
    induction ys generalizing st with
    | nil => rfl
    | cons q qs ih =>
      have visit : st.2.length<N := by simp at room;omega
      have eq : O (0,q) st = V (0,q) st := by
        unfold O V pfW
        cases decodeBy PrefixFreePRF.tupleEmb q with
        | none => rfl
        | some y =>
          simp only
          split_ifs
          · cases st.1.find? (fun e => decide (e.1=y)) with
            | some z => rfl
            | none => simp only [nodeI,law _ visit]
          · rfl
      simp only [FixedScheduleMachine.answers,←eq]
      apply Probability.PMF.bind_congr_on_support
      intro z hz
      rw [ih z.2] <;> try rfl
      rcases nodeO_len p m t ans s (0,q) st z hz with h|⟨e,h⟩ <;> simp_all <;> omega
  unfold nodeOut
  rw [FixedScheduleMachine.scan_run,FixedScheduleMachine.scan_run]
  rw [show FixedScheduleMachine.answers O out xs ([],[])=FixedScheduleMachine.answers V out xs ([],[]) from
    answers xs _ (by simpa using size)]

theorem top (p : PRF.Params) (ell bits : ℕ) (F : W → W → W) (xs : List W)
    (out : ℕ) (C : Machine) (j : ℕ) :
    let A := FixedScheduleMachine.scan xs out C
    mix p ell bits F A j xs.length=hyb p ell bits F A (j+1) := by
  let A := FixedScheduleMachine.scan xs out C
  let N := max xs.length A.time
  have eq := mix_top p ell bits F A j N (Nat.le_max_right ..)
  refine Eq.trans ?_ eq
  apply agree (cp p ell bits) j (j+1) (ansM F j) (selM p F xs.length) (selM p F N) xs.length _ xs out C le_rfl
  intro i hi
  have hN : i<N := hi.trans_le (Nat.le_max_left ..)
  simp [selM,hi,hN]

end Foundations.SuffixHybridSlots
