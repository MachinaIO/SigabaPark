import Definitions.Def_Foundations_SigncryptionCCAIdentityDriver
import Definitions.Def_Foundations_PKE_HybridBootstrap
/-! # Ordinary CCA key generation and native cross-sender decryption
The two-port reducer uses the encryption and decryption clocks to bound
all challenger replies. Keys are drawn from the actual PKE implementation. -/
namespace Foundations.SigncryptionCCARawGame
open SigabaNeo Cslib SigncryptionCCAIdentityDriver
abbrev W := List Bool
theorem bounded (p : PKE.Params) (I : Impl PKE.sig) (b : Bool) (pk sk : W) (q : Fin 2 × W)
    (s : List W) (r : W × List W) (hr : r∈(PKE.ccaOracle p I false b pk sk q s).support) :
    r.1.length≤PKE.cost I+1 := by
  by_cases enc : q.1=PKE.encOp
  · simp only [PKE.ccaOracle,enc,ite_true,Bool.false_eq_true,false_and,ite_false] at hr
    split at hr
    next μ h =>
      obtain ⟨c,hc,rfl⟩:=(PMF.mem_support_map_iff ..).mp hr
      exact PKE.HybridRelay.encAnswer_bound p I pk q.2 b μ h c hc
    next => obtain rfl:=(PMF.mem_support_pure_iff ..).mp hr;simp
  · apply PKE.HybridRelay.host_bound p I pk sk b q s r
    simpa only [PKE.ccaOracle,enc,ite_false] using hr

theorem experiment (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (bit : Bool) (A : Machine 2)
    (ok : PKE.Correct p I) :
    let L:=PKE.cost I+1
    PKE.ccaExp p I false bit (machine sid A L) =
      (PKE.keyGen p I).bind fun keys => A.runWith
        (fun q => SigncryptionCCAIdentity.bySender p I sid bit keys.1 keys.2 (typed A.time L sid q))
        (PKE.view p keys.1) [] := by
  dsimp only
  unfold PKE.ccaExp
  apply Probability.PMF.bind_congr_on_support; rintro ⟨pk,sk⟩ hk
  exact adaptive p I sid bit pk sk _ A _ ok hk (bounded p I bit pk sk)

end Foundations.SigncryptionCCARawGame
