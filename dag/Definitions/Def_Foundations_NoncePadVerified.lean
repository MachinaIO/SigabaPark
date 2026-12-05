import Definitions.Def_Foundations_NoncePadTestRelay

/-! The pad-only verifier returns the packaged Carter–Wegman verification decision on each admitted message, candidate and nonce. -/
namespace Foundations.NoncePadVerified
open Cslib SigabaNeo SigabaNeo.Tape.Prog NonceWordFilter
theorem verdict (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (A : Machine 1) (k j m t v : W)
    (hk : k.length=h) (hj : j.length=f.keyLen) (hm : m.length∈lens) (hv : v.length=f.inLen)
    (fit : (encodeTuple [m,t,v]).length≤A.time) :
    let p := NonceTagSecurity.base bits h f lens
    let O := CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    NoncePadTestRelay.oracle A f.outLen O (0,encodeTuple [m,t,v]) (some k,()) =
      (NonceMAC.accepts (NonceTagMachine.params p f) (NonceTagMachine.system p f h eps H F)
        (k++j) m t v).map fun b => ([b],some k,()) := by
  intro p O
  rw [NoncePadTestRelay.canonical A _ O (fun q s z hz => (CWR.ORf_state p f h eps H _ (0,q) s z hz).1) _ _ _ _ fit]
  dsimp only [O,p]
  rw [NoncePadSigning.signs bits h f lens eps H F wf k j m v hk hj hm hv,
    NonceTagMachine.verify_law p f h eps H F _ _ _ _ (by simp [p,NonceTagSecurity.base,hk,hj]) hm hv,PMF.map_comp,PMF.map_comp]
  rfl
end Foundations.NoncePadVerified
