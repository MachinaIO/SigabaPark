import Definitions.Def_Foundations_PRFOutputBlocks

open Foundations

theorem solution (p : PRF.Params) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) :
    (PRF.idealFun p).bind (fun g => PRFOutputBlocks.collect p g (PRFOutputBlocks.points e)) =
      uniformWord (t*p.outLen) := by
  exact PRFOutputBlocks.ideal_uniform p t e
