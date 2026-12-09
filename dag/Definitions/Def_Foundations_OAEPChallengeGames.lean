import Definitions.Def_Foundations_OAEPChallengeLayers

/-! # Full three-port CCA challenge-programming game hops
For the fixed adversary clock T, coupling all challenge queries incurs
at most 3 T² times the sum of the inverse relevant block spaces. Each
comparison includes key sampling and the complete final state. -/
namespace Foundations.OAEPChallengeGames
open Cslib Cslib.Probability SigabaNeo ROM OAEPGuardedGame OAEPPlusROM
open scoped ENNReal

noncomputable def guarded (f : Format) (T : Trapdoor) (A : Machine 3) (b : Bool) :=
  (TDF.keyGen T.t T.impl).bind fun k =>
    ROM.runAdversary (OAEPMaskingROM.params f.h f.z) A
      (scheme (fun m => decide (OAEPData.valid f.z f.digest m)) (OAEPChallengeLayers.guard f T k.1)
        (decrypt f T k.1 k.2) b)
      (encodeTuple [TDF.paramsWord T.t,unary f.h,unary f.z,f.digest,k.1]) ([],empty)

theorem guarded_hop (f : Format) (T : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPGuardedGame.game f T A b) (guarded f T A b)
      (A.time*((3*A.time:ℕ)*((1/2^f.h:ℝ≥0∞)+1/2^f.z))) := by
  apply CloseTo.bind_right;intro k _
  apply OAEPChallengeClients.adaptive
  · intro m ok;exact OAEPChallengeLayers.guard_law f T k.1 m (of_decide_eq_true ok)
  · exact OAEPChallengeLayers.guard_growth f T k.1
  · exact OAEPTableGrowth.guard_dec f T k.1 k.2

noncomputable def plus (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :=
  (TDF.keyGen D.t D.impl).bind fun k =>
    let dec := fun y => do
      let x ← StateT.lift (TDF.invert D.t D.impl k.2 y)
      let v ← StateT.lift (TDF.eval D.t D.impl k.1 x)
      if v=y then unpad w x else pure none
    ROM.runAdversary (params w) A (scheme (fun m => decide (m.length=w.msg))
      (OAEPChallengeLayers.plus w D k.1) dec b)
      (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]) ([],empty)

theorem plus_hop (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPPlusROM.game w D A b) (plus w D A b)
      (A.time*((3*A.time:ℕ)*((1/2^w.seed:ℝ≥0∞)+1/2^(w.msg+w.tag)))) := by
  apply CloseTo.bind_right;intro k _
  apply OAEPChallengeClients.adaptive
  · intro m ok;exact OAEPChallengeLayers.plus_law w D k.1 m (of_decide_eq_true ok)
  · exact OAEPChallengeLayers.plus_growth w D k.1
  · exact OAEPTableGrowth.plus_dec w D k.1 k.2

noncomputable def rsa (p : RSA.Params) (keys : (RSA.primePairs p.primeBits p.e).Nonempty)
    (m t : ℕ) (A : Machine 3) (b : Bool) :=
  (RSA.modLaw p keys).bind fun pq =>
    let n := pq.1*pq.2
    let w := SAEPPlusRSA.widths n m t
    ROM.runAdversary (params w) A (scheme (fun x => decide (x.length=m))
      (OAEPChallengeLayers.rsa w n p.e) (SAEPPlusRSA.dec w n (SAEPPlusRSA.exponent p.e ((pq.1-1)*(pq.2-1)))) b)
      (encodeTuple (RSA.paramsWords p ++ [SAEPPlusRSA.digits n.size n,unary m,unary t])) ([],empty)

/-- The seed width depends on the sampled modulus. A common lower bound
allows key sampling to remain inside the game. -/
theorem rsa_hop (p : RSA.Params) (keys : (RSA.primePairs p.primeBits p.e).Nonempty)
    (m t k : ℕ) (lower : ∀ pq∈(RSA.modLaw p keys).support,k≤(SAEPPlusRSA.widths (pq.1*pq.2) m t).seed)
    (A : Machine 3) (b : Bool) :
    CloseTo (SAEPPlusRSA.game p keys m t A b) (rsa p keys m t A b)
      (A.time*((3*A.time:ℕ)*(1/2^k:ℝ≥0∞))) := by
  apply CloseTo.bind_right;intro pq hpq
  let n := pq.1*pq.2
  let w := SAEPPlusRSA.widths n m t
  apply OAEPChallengeClients.adaptive
  · intro msg ok st
    have h := OAEPChallengeLayers.rsa_law w n p.e msg (of_decide_eq_true ok) st
    apply h.mono
    gcongr <;> first | exact lower pq hpq | norm_num
  · exact OAEPChallengeLayers.rsa_growth w n p.e
  · exact OAEPTableGrowth.rsa_dec w n _

end Foundations.OAEPChallengeGames
