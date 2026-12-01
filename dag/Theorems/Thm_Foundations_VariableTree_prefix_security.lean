import Definitions.Def_Foundations_VariableTreeStep
import Definitions.Def_Foundations_Impl_NMAC

open Foundations Foundations.VariableTree SigabaNeo

/-- Variable-depth GGM (Theorem 4.11) for the prefix-free game, using one-bit blocks. The explicit intermediate security level separates the costed PRG and prefix-free PRF reductions. -/
theorem Foundations.VariableTree.prefix_security :
  ∃ F D r C d H e : ℕ, ∀ (p : PRG.Params) (mid bits ell : ℕ)
    (g : Impl PRG.sig) (f : List Bool → List Bool),
    p.outLen = 2*p.seedLen → PRGPar.Computes p g f → PRG.WellFormed p g →
    let P := NMAC.cascadeParams (NMAC.prfP mid p.seedLen 1) ell bits
    let E := edgeCost p mid (PRG.cost g)
    ∃ I : Impl PRF.sig,
      (∀ k x : List Bool, k.length = p.seedLen → x.length ≤ ell →
        PrefixFreePRF.eval P I k (x.map fun b => [b]) = PMF.pure (GGM.gstar p.seedLen f k x)) ∧
      PrefixFreePRF.WellFormed P I ∧
      PRF.cost I ≤ C*((mid+bits+p.seedLen+1+ell+1)*E)^d ∧
      (PRG.Secure p g →
       2^((r+2)*mid+2)*(F*((PRG.paramsWord p).length+1+1+mid+1)^D*(PRG.cost g)^r) ≤ 2^p.secBits →
       2^((e+2)*bits)*(16*(ell+1)^2*H*((mid+bits+p.seedLen+1+3*ell+2)*E)^e) ≤ 2^mid →
       PrefixFreePRF.PrefixFreeSecure P I) := by
  sorry
