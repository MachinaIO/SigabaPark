import Definitions.Def_Foundations_FDHInverseWidth

open Foundations SigabaNeo Cslib ROM

/-- A native RSA interval signer cannot instantiate the full-domain permutation
inverse, even if the two methods are compared only on the empty ROM table. -/
theorem solution (h : ROM.Params) (T L E n d : ℕ) (m : Word) (hm : m.length=T)
    (ad : m.length≤h.maxInput) (hn : n<2^L) (hb : 2^h.outLen<n) (hd : d<2^E)
    (f inv : Word → Word) (preserves : (uniformWord h.outLen).map f = uniformWord h.outLen)
    (inverse : Function.LeftInverse inv f) :
    (RSAFDHSigningCall.ordinary T h.outLen L E n d).runWith
      (fun q => ROM.hash h false q.2) m empty ≠
      (ROM.hash h false m empty).map (Prod.map inv id) := by
  exact FDHInverseWidth.ordinary h T L E n d m hm ad hn hb hd f inv preserves inverse
