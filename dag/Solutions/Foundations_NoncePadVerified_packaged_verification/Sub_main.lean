import Definitions.Def_Foundations_NoncePadVerified

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open Cslib SigabaNeo SigabaNeo.Tape.Prog NonceWordFilter
open Foundations.NoncePadVerified

theorem solution (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (A : Machine 1) (k j m t v : W)
    (hk : k.length=h) (hj : j.length=f.keyLen) (hm : m.length∈lens) (hv : v.length=f.inLen)
    (fit : (encodeTuple [m,t,v]).length≤A.time) :
    let p := NonceTagSecurity.base bits h f lens
    let O := CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    NoncePadTestRelay.oracle A f.outLen O (0,encodeTuple [m,t,v]) (some k,()) =
      (NonceMAC.accepts (NonceTagMachine.params p f) (NonceTagMachine.system p f h eps H F)
        (k++j) m t v).map fun b => ([b],some k,()) := by
  exact Foundations.NoncePadVerified.verdict bits h f lens eps H F wf A k j m t v hk hj hm hv fit
