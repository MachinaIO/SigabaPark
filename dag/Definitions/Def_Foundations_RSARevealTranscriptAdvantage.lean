import Definitions.Def_Foundations_RSARevealTranscriptCertificate
/-! # Native RSA inversion advantage from marked transcripts -/
namespace Foundations.RSARevealTranscriptAdvantage
open SigabaNeo SigabaNeo.Lattices.Algo Turing RSATDF RSARevealTranscriptCertificate
noncomputable def mass (A : Machine 1) (rp : RSA.Params) (b T n x : ℕ) [NeZero n] (ms : List Bool) : ENNReal := by
  classical
  let w:=2*rp.primeBits
  let y:=x^rp.e%n
  exact ((RevocationTree.Batch.allCalls (RSARevealRetryMachine.machine w rp.e b T)
    (ms.map (RSARevealTableMachine.argWord w n y))).bind (fun rs =>
      if []∈rs then PMF.pure false else
        let zs:=rs.map val
        let rows:=RSARevealAccepted.replies w zs ms
        let pub:=encodeTuple ((RSARevealAccepted.flags ms).map (RSARevealAccepted.image w rp.e n y zs))
        (A.runWith (fun q (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 rows,())) pub ()).map
          fun z => decide (hit rp n x ms rs z.1))) true

private theorem bindLe {X Y Z : Type} (μ : PMF X) (f : X → PMF Y) (g : X → PMF Z) (y : Y) (z : Z)
    (h : ∀ x,f x y ≤ g x z) : μ.bind f y≤μ.bind g z := by
  simp only [PMF.bind_apply];apply tsum_le_tsum;intro x;exact mul_le_mul_of_nonneg_left (h x) zero_le

private theorem event {X Y : Type} (μ : PMF X) (P : X → Bool) (f : X → PMF Y) (y : Y)
    (h : ∀ x,P x=true → f x=PMF.pure y) : μ.map P true≤μ.bind f y := by
  rw [←PMF.bind_pure_comp]
  apply bindLe
  intro x;by_cases b : P x=true
  · rw [h x b];simp [Function.comp_def,b]
  · simp [Function.comp_def,b,Bool.eq_false_iff.mpr b]

attribute [local irreducible] RSARevealSelectedRecovery.machine RSARevealRetryMachine.machine Machine.run in
theorem lower (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T p q x : ℕ) [NeZero (p*q)] (ms : List Bool)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hn : 1<p*q) (hw : p*q<2^(2*rp.primeBits)) (small : b<p*q) :
    mass A rp b T (p*q) x ms ≤
      ((RSARevealInverter.inverter A rp bs b T ms).run
        (RSABlinderTrial.input (2*rp.primeBits) (p*q) (x^rp.e%(p*q)))) (toBits (2*rp.primeBits) x) := by
  classical
  rw [RSARevealInversionLaw.whole A rp bs b T _ _ ms hn hw (Nat.mod_lt _ (by omega)) small]
  unfold mass RSARevealInversionLaw.experiment
  apply bindLe
  intro rs
  by_cases bad : []∈rs
  · rw [if_pos bad,if_pos bad];simp
  · rw [if_neg bad,if_neg bad]
    apply event
    intro z hz
    exact success rp bs p q x ms rs z.1 ha hg hb hpq hx hn hw (of_decide_eq_true hz)

end Foundations.RSARevealTranscriptAdvantage
