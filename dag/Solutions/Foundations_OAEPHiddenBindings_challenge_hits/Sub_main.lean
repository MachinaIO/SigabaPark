import Definitions.Def_Foundations_OAEPHiddenBindings

namespace Foundations.OAEPHiddenBindings
open SigabaNeo ROM Cslib
variable {σ : Type}

theorem _root_.solution (p : Params) (hidden : σ → Word → Option Word)
    (other : Fin 2 × Word → StateT (σ × ROM.State) PMF Word)
    (A : Machine 3) (x : Word) (s : σ × ROM.State) :
    let h := fun b => step p b hidden other
    |(((A.runWith (h false) x (s,false)).map Prod.fst) [true]).toReal -
      (((A.runWith (h true) x (s,false)).map Prod.fst) [true]).toReal| ≤
      prob (A.runWith (h false) x (s,false)) (fun z => z.2.2=true) := by
  exact coupled p hidden other A x s

end Foundations.OAEPHiddenBindings
