import Definitions.Def_Foundations_QFetchU

open Foundations

theorem solution :
    Nonempty (LamportR.QFetchKit (fun _ l N => l + 2 + 3*(l+N+3)*(7+(l+N+3)))) := ⟨QFetchU.kit⟩
