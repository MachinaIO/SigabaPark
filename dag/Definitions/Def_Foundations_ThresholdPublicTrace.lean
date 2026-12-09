import Definitions.Def_Foundations_ThresholdSigVariants
import CslibFrontier.Probability.PMF.Expect

/-! Section 22.2.5. A public tracer that identifies the actual signer set
distinguishes threshold signing from any ordinary signer in one query. The
coin chooses two different legal coalitions; the test checks whether tracing
the returned signature guesses that coin. -/
namespace Foundations.ThresholdPublicTrace
open SigabaNeo Threshold Cslib Probability Cslib.Probability.PMF ThresholdSigVariants

def selected (J K : Finset ℕ) (b : Bool) := if b then J else K

noncomputable def probe (J K : Finset ℕ) (respond : Finset ℕ → PMF Word)
    (read : Word → PMF (Option (Finset ℕ))) : PMF Bool :=
  (uniformOfFintype Bool).bind fun b => (respond (selected J K b)).bind fun s =>
    (read s).map (fun z => decide (decide (z=some J)=b))

theorem trace_query (T : Machine) (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig)
    (ht : traceCorrect T p f) (k : Word × Word × Word) (hk : k∈(ThresholdSig.keyGen p f).support)
    (m : Word) (hm : ThresholdSig.IsMsg p m) (J : Finset ℕ) (hj : IsIndexSet p.n p.t J) :
    (signTogether p f k m J).bind (traced T k.1 m) = PMF.pure (some J) := by
  unfold signTogether
  simp only [bind,PMF.bind_bind,PMF.pure_bind,pure]
  trans (ThresholdSig.signAt p f k.2.2 m J).bind (fun _ => PMF.pure (some J))
  · apply Cslib.Probability.PMF.bind_congr_on_support
    intro ss hs
    trans (ThresholdSig.combine p f k.2.1 m J ss).bind (fun _ => PMF.pure (some J))
    · apply Cslib.Probability.PMF.bind_congr_on_support
      intro o ho
      obtain ⟨z,hz,htz⟩ := ht k hk m J hm hj ss hs o ho
      simpa [hz] using htz
    · simp
  · simp

theorem threshold (T : Machine) (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig)
    (ht : traceCorrect T p f) (m : Word) (hm : ThresholdSig.IsMsg p m) (J K : Finset ℕ)
    (hj : IsIndexSet p.n p.t J) (hk : IsIndexSet p.n p.t K) (hne : J≠K) :
    ((ThresholdSig.keyGen p f).bind fun k => probe J K (signTogether p f k m) (traced T k.1 m))=PMF.pure true := by
  trans (ThresholdSig.keyGen p f).bind (fun _ => PMF.pure true)
  · apply Cslib.Probability.PMF.bind_congr_on_support
    intro k hs
    unfold probe
    trans (uniformOfFintype Bool).bind (fun _ => PMF.pure true)
    · apply Cslib.Probability.PMF.bind_congr_on_support
      intro b _
      rw [← PMF.map_bind]
      cases b <;> simp [selected,trace_query T p f ht k hs m hm _ hj,trace_query T p f ht k hs m hm _ hk,hne.symm]
    · simp
  · simp

theorem ordinary (J K : Finset ℕ) (sign : PMF Word) (read : Word → PMF (Option (Finset ℕ))) :
    probe J K (fun _ => sign) read=uniformOfFintype Bool := by
  unfold probe
  rw [PMF.bind_comm]
  trans sign.bind (fun _ => uniformOfFintype Bool)
  · apply Cslib.Probability.PMF.bind_congr_on_support
    intro s _
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    trans (read s).bind (fun _ => uniformOfFintype Bool)
    · apply Cslib.Probability.PMF.bind_congr_on_support
      intro z _
      by_cases h : z=some J
      · simpa [h,PMF.bind_pure_comp] using (uniformOfFintype_map_equiv (Equiv.refl Bool))
      · let e : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
        have eq : (fun b : Bool => decide (decide (z=some J)=b)) = e := by
          funext b;cases b <;> simp [h,e]
        change ((uniformOfFintype Bool).map (fun b => decide (decide (z=some J)=b)))=_
        rw [eq]; exact uniformOfFintype_map_equiv e
    · simp
  · simp

end Foundations.ThresholdPublicTrace
