import Definitions.Def_Foundations_NoncePadFilteredGame

open SigabaNeo Cslib Foundations Foundations.NoncePadJournalJob
open Foundations.NoncePadFilteredGame

theorem solution (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig)
    (wf : PRF.WellFormed f F) (A : Machine 1) (x : W) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    let D := NoncePadFiltered.machine p f h eps H A
    (uniformWord f.keyLen).bind (fun j => (D.runWith (PRF.evalOracle f.inLen (PRF.eval f F j)) x ()).map
      (fun z => MAC.Accepts z.1))=NonceMAC.forgeExp m (NonceTagMachine.system p f h eps H F) A := by
  exact Foundations.NoncePadFilteredGame.real bits h f lens eps H F wf A x
