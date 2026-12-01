import Definitions.Def_Foundations_SuffixNativeCoefficient

open Foundations SigabaNeo Cslib Foundations.Cascade Foundations.NMAC Foundations.SuffixCellAdvantage Foundations.Cascade.PublicPacketCost Foundations.HashExtensionBlock Foundations.CommonSuffixBound Foundations.HashExtensionPair Foundations.CommonSuffixMachine Foundations.SuffixNativeCoefficient

theorem solution (s k n bits Q L : ℕ) (f G : Impl PRF.sig) (F : List Bool → List Bool → List Bool)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (impl : IsCascade (prfP s k n) (L+1) bits F G)
    (wf : PrefixFreePRF.WellFormed (cp (prfP s k n) (L+1) bits) G)
    (m : Fin Q ↪ Msg) (hm : ∀ i, admissible (cp (prfP s k n) (L+1) bits) (m i))
    (hl : ∀ i,(m i).length≤L) (space : L*Q<2^n) (d : ℝ) (hd : 0≤d) :
    let p := prfP s k n
    let c := cp p (L+1) bits
    let ms := List.ofFn (queries c m)
    let x : Args := ⟨s,bits,k,n,L+1,0,f,probe c ms⟩
    (∀ j<L+1,∀ i<min Q x.A.time,advantage p f (tester x j i)≤d) →
      original c G m ≤ ((L+1:ℕ):ℝ)*Q*d + (Q.choose 2:ℝ)/2^k := by
  exact collision s k n bits Q L f G F hc hw impl wf m hm hl space d hd
