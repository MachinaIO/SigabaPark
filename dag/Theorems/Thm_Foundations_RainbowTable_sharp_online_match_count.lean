import Definitions.Def_Foundations_RainbowTableEndpointCosts

open Foundations RainbowTable RainbowTableEndpointCosts

theorem Foundations.RainbowTable.sharp_online_match_count
    (endpoint : Word) (starts : List Word) (t m : ℕ) :
    let rows := (prepare (fun _ _ => endpoint) (t+1) starts).1
    total rows (List.replicate m endpoint)=m*starts.length := by
  sorry
