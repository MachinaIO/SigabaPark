import Definitions.Def_Foundations_IDPrivatePortLaw

open Foundations
open SigabaNeo Cslib IDHostCircuit ShamirRoot IDPrivateRouter IDPrivatePort
open Foundations.IDPrivatePortLaw

/-- Each forwarded answer resumes the original caller. A canonical unmarked slot runs its own verifier transition; invalid requests preserve the entire bank. -/
theorem solution (i : Job) (ch : Fin 4) (M : Machine) (vk q w : W) (phase : Bool) (l : List W)
    (fit : (packed vk q w phase l).length ≤ i.N) :
    (post ch i M).M.run (packed vk q w phase l) =
      ((invoke (decide (ch=2)) i M).M.run (packed vk q w phase l)).map (resume i.mark ch vk q w phase l) := by
  exact Foundations.IDPrivatePortLaw.run i ch M vk q w phase l fit
