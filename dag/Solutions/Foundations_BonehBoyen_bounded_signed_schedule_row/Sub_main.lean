import Definitions.Def_Foundations_BonehBoyenSlotWorker

namespace Foundations.BonehBoyen.SlotWorker
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints

theorem _root_.solution (P : CP) (d : ℕ) (a blind u : F P) (us : List (F P)) (B : ℕ)
    (hu : u∈us) (cap : us.length≤d) (good : -a∉us)
    (fit : (eval id (SearchWrapper.fields P.val d a.val 0 true).flatten [] (job P blind us u)).length≤B) :
    (worker P us.length B).M.run (eval id (SearchWrapper.fields P.val d a.val 0 true).flatten [] (job P blind us u))=PMF.pure (row P a blind us u) :=
  Foundations.BonehBoyen.SlotWorker.row_run P d a blind u us B hu cap good fit
end Foundations.BonehBoyen.SlotWorker
