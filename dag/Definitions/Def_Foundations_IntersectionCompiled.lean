import Definitions.Def_Foundations_IntersectionSimulator

/-! # End-to-end costed honest-client PSI privacy from OPRF and PRF security
Boneh–Shoup §12.9, pp. 511–512. The two supplied implementation components
are a single honest OPRF transcript simulator and the public encoder of the
tag view (Alice's ordered vector and Bob's multiset). The two reductions and
the entire multi-session simulator are explicit tape machines.
-/
namespace Foundations.IntersectionCompiled
open SigabaNeo Cslib Turing IntersectionSessions IntersectionComputational SessionSplice IntersectionSimulator

noncomputable def prfFactor {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (hi : Function.Injective ids) (S H : Machine) :=
  PRFOutputBlocks.Reduction.factor 0 p (u+v) (IntersectionOracle.embedding ids hi) *
    (500000*bound p u v S H)

theorem client {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig) (hprf : PRF.Secure p I)
    (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (F : Wd → PRF.Funs p.inLen p.outLen) (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x,
      PRF.eval p I k (PRF.funWord x) = PMF.pure (PRF.funWord (F k x)))
    (session : Wd → BitString p.inLen → PMF Wd) (sim : BitString p.inLen → BitString p.outLen → PMF Wd)
    (d N : ℕ) (hm : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, fits N (session k x))
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, localBits d (session k x) (sim x (F k x)))
    (header : View u p.outLen → Wd) (S H A : Machine)
    (hS : ∀ x y, S.run (encodeTuple [PRF.funWord x,PRF.funWord y]) = sim x y)
    (hH : ∀ z : Index u v → BitString p.outLen,H.run (IntersectionBatch.flat z) =
      PMF.pure (header (IntersectionTagView.view overlap z))) :
    let W := max N S.time
    |accept (protocol p ids overlap F session (framed header) A) -
      accept (decision (render (framed header)) A (simulator v p.outLen overlap (ids ∘ Sum.inl)
        (fun x y => extendTrace (sim x y))))| ≤
        u*delta d W (2*H.time+1+u*(2*W+1)) A +
        Real.sqrt ((prfFactor p ids hi S H : ℝ)*A.cost / 2^p.secBits) := by
  dsimp only
  let W := max N S.time
  have hn (x y) : fits W (sim x y) := by
    intro w hw
    rw [← hS] at hw
    exact (ElGamalM.length_le_time_of_mem _ _ _ hw).trans (le_max_right ..)
  have hh (z : Index u v → BitString p.outLen) :
      ((framed header) (IntersectionTagView.view overlap z)).length ≤ 2*H.time+1 := by
    have hm : header (IntersectionTagView.view overlap z) ∈ (H.run (IntersectionBatch.flat z)).support := by
      rw [hH];simp
    have hl := ElGamalM.length_le_time_of_mem _ _ _ hm
    simp only [framed,SigabaNeo.Tape.Prog.length_frame];omega
  have hc := honest_client p I hprf ids hi overlap F eval session sim d W (2*H.time+1)
    (fun k hk x w hw => (hm k hk x w hw).trans (le_max_left ..)) hn hs (framed header) hh
    (batch p ids S H) A (realizes p ids overlap sim header S H hS hH)
  apply hc.trans
  apply add_le_add le_rfl
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 500000 (IntersectionSimulator.cost p ids S H))

end Foundations.IntersectionCompiled
