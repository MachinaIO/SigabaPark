import Definitions.Def_Foundations_AKEROMConfirmation

open Foundations
open SigabaNeo Cslib AKEPartner AKEConfirmation
open AKEROMConfirmation

theorem solution {ports : ℕ} {S : Type} (O : Q ports → StateT S PMF W)
    (action : Q ports → S → Action) (A : Machine ports) (s : S) (input : W → W → W)
    (p : ROM.Params) (table : ROM.State) (x : W) (m n : ℕ) (second : Bool)
    (fits : x.length≤p.maxInput) (fresh : table.table.lookup x=none) (width : p.outLen=m+(n+n)) :
    ((ROM.hash p false x table).bind (fun r => tryTag O action A s input second (splitWord m n r.1))) true ≤
      (A.time : ENNReal)*((1:ENNReal)/2^n) := by
  exact AKEROMConfirmation.fresh_bound O action A s input p table x m n second fits fresh width
