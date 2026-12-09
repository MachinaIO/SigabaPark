import Definitions.Def_Foundations_ProximityTranscriptSecurity

open Foundations SigabaNeo Cslib Foundations.ProximityTranscriptSecurity Foundations.PRFOutputBlocks Foundations.ProximityAffineTape

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (P t h w : ℕ) [Fact P.Prime]
    (e : Fin t ↪ (Fin p.inLen → Bool)) (a b : Fin t → ZMod P)
    (μ : PMF (Fin t → ZMod P)) (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s*Reduction.factor s p t e ≤ 2^p.secBits)
    (hw : 2*P ≤ 2^w) (hl : p.outLen=2*h) (A : Machine) :
    let Q := params s p t
    let g := Generator.impl s p I t e
    |A.acceptProb (μ.bind (fun r => (PRG.realInstance Q g).bind
       (machine Q w h (2*t) (forms a b r)).run)) -
      A.acceptProb (μ.bind (simulator w))| ≤
      Real.sqrt ((500000*(budget Q w h (2*t) (4*t) : ℝ)*A.cost)/2^s) +
      (2*t : ℕ)*(((2^h % P : ℕ):ℝ)/(2:ℝ)^h) := by
  exact ProximityTranscriptSecurity.average s p I P t h w e a b μ hf hs hbits hw hl A
