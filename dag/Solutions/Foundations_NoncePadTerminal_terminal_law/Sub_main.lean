import Definitions.Def_Foundations_NoncePadTerminal

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open NonceWordFilter (W Signed)
open Foundations.NoncePadTerminal

theorem solution (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (k j q : W) (hk : k.length=h) (hj : j.length=f.keyLen) (s : Signed) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    let I := NonceTagMachine.system p f h eps H F
    let O := CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    check O k m s q=NonceMAC.forgeryWins m I (k++j) s q := by
  exact Foundations.NoncePadTerminal.exact_check bits h f lens eps H F wf k j q hk hj s
