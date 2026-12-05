import Definitions.Def_Foundations_NoncePadDuplexMachine

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib NonceWordFilter
open NoncePadDuplexWire (request pre post code)
open Foundations.NoncePadDuplexMachine

theorem solution (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (A : Machine 1) (sign : Bool) (k j m t v : W)
    (hk : k.length=h) (hj : j.length=f.keyLen) (hm : m.length∈lens) (hv : v.length=f.inLen)
    (fit : (request sign m t v).length≤A.time) :
    let p := NonceTagSecurity.base bits h f lens
    let O := CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    let P := NonceTagMachine.params p f
    let I := NonceTagMachine.system p f h eps H F
    oracle A f.outLen O (0,request sign m t v) (some k,()) =
      (if sign then NonceMAC.sign P I (k++j) m v else
        (NonceMAC.accepts P I (k++j) m t v).map encBit).map fun b => (b,some k,()) := by
  exact Foundations.NoncePadDuplexMachine.packaged bits h f lens eps H F wf A sign k j m t v hk hj hm hv fit
