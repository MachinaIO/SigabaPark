import Definitions.Def_Foundations_CramerShoup_Bound
import Theorems.Thm_Foundations_CramerShoup_rejectBound
import Theorems.Thm_Foundations_CramerShoup_hideClose

open SigabaNeo Foundations

theorem solution (C : CramerShoup.Comp) (hv : C.P.Valid)
    {secK zLen : ℕ} (hK : C.pK = ElGamal.kdfParams C.P secK zLen)
    (hWD : KDF.WellDefined C.pK C.h) (hlen : C.pC.keyLen = C.pK.zLen)
    (hdig : 2 ^ C.pH.digestLen ≤ C.P.q) (hHWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b]))
    {impl : Impl PKE.sig} {D : PMF ℕ} {st : ℕ → CramerShoup.Rest → List Bool}
    (hl : CramerShoup.Laws C impl D st) (hD : ∀ a ∈ D.support, a < C.P.q) {c : ℝ} (hc : 1 ≤ c)
    (hDc : ∀ a, D a ≤ ENNReal.ofReal c * NumberKit.uniformZ C.P.q a) (A : Machine 2)
    (Bd Bk : Bool → Machine) (Bt : Bool → Machine 1) (Bs : Machine 2)
    (hBd : ∀ b, CramerShoup.DDHLaw C b A D (Bd b)) (hBt : ∀ b, CramerShoup.TCRLaw C b A D (Bt b))
    (hBk : ∀ b, CramerShoup.KDFLaw C b A D (Bk b)) (hBs : CramerShoup.CipherLaw C A D Bs) :
    |outputsOne (PKE.ccaExp C.p impl true false A) - outputsOne (PKE.ccaExp C.p impl true true A)|
      ≤ (|(Bd false).acceptProb C.P.desc.ddhReal - (Bd false).acceptProb C.P.desc.ddhIdeal| +
          |(Bd true).acceptProb C.P.desc.ddhReal - (Bd true).acceptProb C.P.desc.ddhIdeal|) +
        (prob (TCRHash.tcrExp C.pH C.hH (Bt false)) (fun w => w = true) +
          prob (TCRHash.tcrExp C.pH C.hH (Bt true)) (fun w => w = true)) +
        (|KDF.kdfProb C.pK C.h false (Bk false) - KDF.kdfProb C.pK C.h true (Bk false)| +
          |KDF.kdfProb C.pK C.h false (Bk true) - KDF.kdfProb C.pK C.h true (Bk true)|) +
        |outputsOne (AE.ccaExp C.pC C.e true false Bs) - outputsOne (AE.ccaExp C.pC C.e true true Bs)|
        + 2 * CramerShoup.statErr C.P.q c A.time :=
  CramerShoup.advantage_le C hv hK hWD hlen hl hD hc hDc
    (Foundations.CramerShoup.rejectBound C hv hdig hHWD hM) (Foundations.CramerShoup.hideClose C hv)
    A Bd Bk Bt Bs hBd hBt hBk hBs
