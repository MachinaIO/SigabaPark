import Definitions.Def_Foundations_SealedTagIdealAssembly

open Foundations
open SigabaNeo Cslib Probability.PMF SealedTagTrials SealedTagOneSignature
open Foundations.SealedTagIdealAssembly

theorem Foundations.SealedTagIdealAssembly.fresh_bit_bound (p : MAC.Params) (I : Impl MAC.sig) (v n t : ℕ)
    (quota : ∀ A : Machine 1, WinBits p.secBits A.cost (prob (EtM.OneTime.forge p I A) (·=true)))
    (w : W) (ivs : List W) :
    WinBits p.secBits (SealedTagFreshMachine.budget p n t)
      (prob ((uniformWord p.keyLen).bind fun k => fresh p I k v n t w ivs) (·=true)) := by
  sorry
