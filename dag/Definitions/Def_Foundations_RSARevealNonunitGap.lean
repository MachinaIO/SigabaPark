import Definitions.Def_Foundations_RSARevealFixedMask
import Definitions.Def_Foundations_RSARevealInversionLaw

/-! # The nonunit branch precedes the retry sampler in the semantic RSA game
At zero retries the semantic strategy inverts a zero challenge with certainty,
whereas the existing tape inverter returns its empty failure word. This holds
even for a one-slot table and independently of both client strategies. -/
namespace Foundations.RSARevealNonunitGap
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSARevealResidues RevealInversion

theorem emptyTrial (w e b n u : ℕ) (hn : 1<n) (hw : n<2^w) (hu : u<n) (hb : b<n) :
    (RSARevealRetryMachine.machine w e b 0).run (RSABlinderTrial.input w n u)=PMF.pure [] := by
  have law:=RSARevealRetryMachine.run w e b 0 n u hn hw hu hb
  simp only [RSARevealTrialLaw.trials] at law
  let mu:=(RSARevealRetryMachine.machine w e b 0).run (RSABlinderTrial.input w n u)
  have h : ∀ r∈mu.support,r=[] := by
    intro r hr
    have mem : RSARevealRetryMachine.decode r ∈ (mu.map RSARevealRetryMachine.decode).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
    change mu.map RSARevealRetryMachine.decode=PMF.pure none at law
    rw [law,PMF.mem_support_pure_iff] at mem
    by_contra ne
    simp [RSARevealRetryMachine.decode,ne] at mem
  have same : mu.bind PMF.pure=mu.bind (fun _ => PMF.pure ([] : List Bool)) :=
    by apply Probability.PMF.bind_congr_on_support;exact fun a ha => congrArg PMF.pure (h a ha)
  simpa [mu] using same

theorem discrepancy (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (n b t : ℕ) [NeZero n]
    [Nontrivial (Z n)] (strategy : Strategy (Fin 1) (Z n) (Z n)) (flag : Bool)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (hb : b<n) (he : 0<rp.e) :
    RSARevealFixedMask.fixed rp.e b 0 hb strategy t 0 (fun _ => flag)=1 ∧
    (RSARevealInverter.inverter A rp bs b 0 [flag]).run (RSABlinderTrial.input (2*rp.primeBits) n 0)=PMF.pure [] := by
  constructor
  · simp [RSARevealFixedMask.fixed,ThresholdRSAThreeResidues.publicRoot,zero_pow (Nat.ne_of_gt he)]
  · rw [RSARevealInversionLaw.whole _ _ _ _ _ _ _ _ hn hw (by omega) hb]
    simp only [RSARevealInversionLaw.experiment,List.map_cons,List.map_nil,RevocationTree.Batch.allCalls]
    have h0:=emptyTrial _ rp.e b n 0 hn hw (by omega) hb
    have h1:=emptyTrial _ rp.e b n 1 hn hw hn hb
    cases flag <;> simp [RSARevealTableMachine.argWord,h0,h1,PMF.pure_map]
end Foundations.RSARevealNonunitGap
