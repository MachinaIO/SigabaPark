import Definitions.Def_Foundations_SuffixNativeCoefficient

open Foundations SigabaNeo Cslib Foundations.Cascade Foundations.NMAC Foundations.SuffixCellAdvantage Foundations.Cascade.PublicPacketCost Foundations.HashExtensionBlock Foundations.CommonSuffixBound Foundations.HashExtensionPair Foundations.CommonSuffixMachine Foundations.SuffixNativeCoefficient

theorem solution {M : Type} [Fintype M] [DecidableEq M] (s k n bits L Q : ℕ) (f G : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool) (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (impl : IsCascade (prfP s k n) (L+1) bits F G)
    (wf : PrefixFreePRF.WellFormed (cp (prfP s k n) (L+1) bits) G) (msg : M ↪ Msg)
    (hm : ∀ i, admissible (cp (prfP s k n) (L+1) bits) (msg i)) (hl : ∀ i,(msg i).length≤L)
    (space : L*Q<2^n) (D : PMF (CommonSuffixMixture.Batch M Q)) :
    let p := prfP s k n
    let c := cp p (L+1) bits
    ∃ z : Candidate M Q L, let B := selected s k n bits L Q f msg z
      B.cost≤budget s k n bits L Q f msg z ∧
      prob (D.bind fun b => (uniformWord k).map fun key => decide
        (¬Function.Injective (value c G key ∘ (b.2.trans msg)))) (·=true) ≤
        ((L+1:ℕ):ℝ)*Q*advantage p f B+(Q.choose 2:ℝ)/2^k := by
  exact mixture s k n bits L Q f G F hc hw impl wf msg hm hl space D
