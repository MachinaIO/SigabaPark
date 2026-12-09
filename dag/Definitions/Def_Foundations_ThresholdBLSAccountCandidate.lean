import Definitions.Def_Foundations_ThresholdBLSAccountSource

/-! Recover the exact submitted wire tuple from a successful accountable-game event. -/
namespace Foundations.ThresholdBLSAccountCandidate
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource
variable {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W) {N : ℕ}

theorem canonical {m : M} {w : W} (h : decodeBy code w=some m) : code m=w := by
  unfold decodeBy at h
  split at h
  next e => exact Option.some.inj h ▸ Classical.choose_spec e
  next => contradiction

theorem mask (bs : W) (h : bs.length=N) :
    List.ofFn (fun i : Fin N => decide (i∈Finset.univ.filter
      (fun j : Fin N => bs[j.val]?.getD false)))=bs := by
  apply List.ext_getElem
  · simp [h]
  · intro i h₁ h₂
    simp [List.getElem?_eq_getElem h₂]

theorem wire (v : Fin N) (raw : W) (hit : v∈(ThresholdBLSAccountSource.output code N raw).2.1) :
    let o := ThresholdBLSAccountSource.output code N raw
    raw=encodeTuple [code o.1,List.ofFn (fun i : Fin N => decide (i∈o.2.1)),o.2.2] := by
  unfold ThresholdBLSAccountSource.output at *
  dsimp only
  split at hit
  next m bs sig he =>
    by_cases someMsg : ∃ msg,decodeBy code m=some msg
    · obtain ⟨msg,hd⟩ := someMsg
      by_cases good : encodeTuple [m,bs,sig]=raw ∧ bs.length=N
      · have hm := canonical code hd
        have hbs := mask bs good.2
        simp only [he,hd,good.1,good.2,ne_eq,not_true_eq_false,or_self,ite_false,Id.run_pure,hm]
        exact good.1.symm.trans (congrArg (fun b => encodeTuple [m,b,sig]) hbs.symm)
      · have bad : encodeTuple [m,bs,sig]≠raw ∨ bs.length≠N := by tauto
        simp [hd,bad] at hit
    · have hd : decodeBy code m=none := Option.eq_none_iff_forall_not_mem.mpr (by simpa [Option.mem_def] using someMsg)
      simp [hd] at hit
  next => simp_all

end Foundations.ThresholdBLSAccountCandidate
