import Definitions.Def_Foundations_VariableTreeStep
import Definitions.Def_Foundations_Impl_NMAC
import Definitions.Def_Foundations_Impl_GGM_Uniform
import Definitions.Def_Foundations_Impl_GGM_HMainP
import Definitions.Def_Foundations_Cascade_ClosedReduction
import Definitions.Def_Foundations_Cascade_Cost
import Definitions.Def_Foundations_Cascade_Final

open Foundations Foundations.VariableTree SigabaNeo

private theorem walk (n : ℕ) (f : List Bool → List Bool) (k x : List Bool) :
    NMAC.cascade (GGM.gstar n f) k (x.map fun b => [b]) = GGM.gstar n f k x := by
  induction x generalizing k with
  | nil => rfl
  | cons b t ih => exact ih (GGM.halfW n b (f k))

theorem solution :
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
  obtain ⟨F,D,r,hR⟩ := GGMU.reduction_uniform_of (GGMU.redKit_uniform_of
    (GGMU.handler_uniform_of GGMRoutine.routine_of_machine_main GGMGP.handlerMachine_uniform) GGMU.pre_uniform)
  obtain ⟨C,d,H,e,hC⟩ := Cascade.pfSecure_uniform_of Cascade.Tape.exists_uniform Cascade.ClosedReduction.uniform
  refine ⟨F,D,r,C,d,H,e,?_⟩
  intro p mid bits ell g f hL hf hw
  let J := edge p mid g
  have hj := edge_law p mid g f hf hw hL
  have hc := edge_cost p mid g
  have hlen := PRGPar.length_of_wellFormed hf hw
  have hlen' (s : List Bool) (hs : s.length = p.seedLen) : (f s).length = p.seedLen+p.seedLen := by
    rw [hlen s hs,hL,two_mul]
  have hjw := GGM.wellFormed_of_isGGM p 1 mid f hlen' J hj
  obtain ⟨I,hLaw,hcost,hsec⟩ := hC p.seedLen 1 ell mid bits J (GGM.gstar p.seedLen f) hj hjw
  refine ⟨I,?_,?_,?_,?_⟩
  · intro k x hk hx
    have hin : PrefixFreePRF.IsInput (NMAC.cascadeParams (NMAC.prfP mid p.seedLen 1) ell bits) (x.map fun b => [b]) := by
      refine ⟨by simpa [NMAC.cascadeParams] using hx,?_⟩
      intro a ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      rfl
    rw [hLaw k _ hk hin,walk]
  · intro k xs hk hx y hy
    rw [hLaw k xs hk hx, PMF.support_pure,Set.mem_singleton_iff] at hy
    subst y
    exact NMAC.length_cascade _ p.seedLen 1 (fun t a ht _ => GGM.length_gstar _ _ hlen' a t ht)
      xs k hk hx.2
  · exact hcost.trans (by gcongr)
  · intro hG h₁ h₂
    apply hsec
    · apply GGM.secure_of_reductionLaw p 1 mid 0 r
        (F*((PRG.paramsWord p).length+1+1+mid+1)^D*(PRG.cost g)^r)
        hL (by decide) g f hf hlen hG J hj _ (by simpa using h₁)
      intro A
      obtain ⟨B,hl,hb⟩ := hR p 1 mid 0 hL g f hf hlen A
      exact ⟨B,hl,hb.trans (le_of_eq (by simp [GGMU.sizeG,mul_pow];ring))⟩
    · apply le_trans _ h₂
      gcongr
