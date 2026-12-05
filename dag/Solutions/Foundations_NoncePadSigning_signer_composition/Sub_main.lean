import Definitions.Def_Foundations_NoncePadSigning

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib CWR NonceWordFilter
open Foundations.NoncePadSigning

theorem solution (bits h C T : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ)
    (H : Impl UHF.sig) (F : Impl PRF.sig) (wf : PRF.WellFormed f F)
    (k j m v : W) (xs : List W) (hk : k.length=h) (hj : j.length=f.keyLen)
    (hm : m.length∈lens) (hv : v.length=f.inLen) (mc : m.length≤C) (vc : v.length≤C)
    (hl : (encodeTuple xs).length≤C) (count : xs.length≤T) (each : ∀ x ∈ xs,x.length≤C) :
    let p := NonceTagSecurity.base bits h f lens
    let O := ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    let S := NonceMAC.sign (NonceTagMachine.params p f) (NonceTagMachine.system p f h eps H F) (k++j) m v
    ((NoncePadAdmission.machine C T).run (encodeTuple [m,v,encodeTuple xs])).bind (fun out =>
      match decodeArgs 2 out with
      | some [job,log] => (O (0,job) (some k,())).map (fun z => (z.1,log))
      | _ => PMF.pure ([],encodeTuple xs)) =
      if v∈xs then PMF.pure ([],encodeTuple xs) else S.map (fun z => (z,encodeTuple (v::xs))) := by
  exact Foundations.NoncePadSigning.fresh bits h C T f lens eps H F wf k j m v xs hk hj hm hv mc vc hl count each
