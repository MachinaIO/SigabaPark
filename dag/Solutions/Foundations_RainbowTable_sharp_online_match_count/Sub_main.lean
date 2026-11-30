import Definitions.Def_Foundations_RainbowTableEndpointCosts

open Foundations RainbowTable RainbowTableEndpointCosts

theorem solution
    (endpoint : Word) (starts : List Word) (t m : ℕ) :
    let rows := (prepare (fun _ _ => endpoint) (t+1) starts).1
    total rows (List.replicate m endpoint)=m*starts.length := by
  exact saturated_table endpoint starts t m
