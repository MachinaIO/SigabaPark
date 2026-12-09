import Definitions.Def_Foundations_NoncePadFiltered

open SigabaNeo Cslib Foundations Foundations.NoncePadJournalJob
open Foundations.NoncePadFiltered

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1)
    (pad : Oracle Unit) (x : W) :
    let m := NonceTagMachine.params p f
    let G := logical (CWR.ORf p f h eps H pad)
    (machine p f h eps H A).runWith pad x ()=(uniformWord h).bind fun k =>
      ((NoncePadPairJournal.machine m A).runWith (NoncePadJournalDriver.joint m G) [] ([[]],some k,())).map
        fun z => (z.1,z.2.2.2) := by
  exact Foundations.NoncePadFiltered.sampled p f h eps H A pad x
