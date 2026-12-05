import Definitions.Def_Foundations_NoncePadSession

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib NonceWordFilter
open Foundations.NoncePadSession

theorem solution (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (A : Machine 1) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    NonceMAC.forgeExp m (NonceTagMachine.system p f h eps H F) A =
      (uniformWord h).bind fun k => (uniformWord f.keyLen).bind fun j =>
        game m (CWR.ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))) k A := by
  exact Foundations.NoncePadSession.exact_game bits h f lens eps H F wf A
