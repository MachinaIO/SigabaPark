import Definitions.Def_Foundations_NMAC_Uniform

/-! # NMAC collision reductions with fixed-length answers on valid queries -/
namespace Foundations.NMAC
open SigabaNeo Cslib Foundations.Cascade
open scoped ENNReal

section
variable (secBits kappa n ell secBits' : ℕ) (F : List Bool → List Bool → List Bool)

def Red2LawB (t : ℕ) (A B : Machine 1) : Prop :=
  ∀ g : List (List Bool) → PMF (List Bool),
    (∀ xs, PrefixFreePRF.IsInput (p2 secBits kappa n ell secBits') xs → ∀ y ∈ (g xs).support, y.length = kappa) →
    (B.runWith (PrefixFreePRF.pfOracle (p2 secBits kappa n ell secBits') g)
      (PrefixFreePRF.paramsWord (p2 secBits kappa n ell secBits')) []).map Prod.fst =
      colLaw secBits kappa n ell secBits' t A g

theorem b2_realB (t : ℕ) (A B : Machine 1) (hF : ∀ k x : List Bool, k.length = kappa → x.length = n → (F k x).length = kappa) (hB : Red2LawB secBits kappa n ell secBits' t A B) :
    (PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits') (casLaw kappa F) B).map Prod.fst =
      (uniformWord kappa).bind fun k1 =>
        colLaw secBits kappa n ell secBits' t A (fun xs => PMF.pure (cascade F k1 xs)) := by
  unfold PrefixFreePRF.pfExp casLaw
  rw [PMF.map_bind, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k1 hk
  apply hB
  intro xs hx y hy
  rw [PMF.mem_support_pure_iff] at hy
  subst y
  exact length_cascade F kappa n hF xs k1 (BitString.length_of_mem_support_uniformList hk) hx.2

theorem b2_ideal_leB (t : ℕ) (A B : Machine 1) (hB : Red2LawB secBits kappa n ell secBits' t A B) :
    ((PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits')
      (PrefixFreePRF.idealFun (p2 secBits kappa n ell secBits')) B).map Prod.fst) [true] ≤
      1 / 2 ^ kappa := by
  unfold PrefixFreePRF.pfExp PrefixFreePRF.idealFun
  rw [PMF.pure_bind, hB (fun _ => uniformWord (p2 secBits kappa n ell secBits').outLen) (fun _ _ _ hy => BitString.length_of_mem_support_uniformList hy)]
  unfold colLaw
  refine bind_apply_le_const _ _ _ _ fun x => ?_
  refine bind_apply_le_const _ _ _ _ fun i => ?_
  refine bind_apply_le_const _ _ _ _ fun j => ?_
  unfold pairOut
  split_ifs with h
  · refine bind_apply_le_const _ _ _ _ fun u => ?_
    rw [map_eq_apply]
    exact BitString.uniformList_apply_le _ _
  · simp

end

end Foundations.NMAC
