import Definitions.Def_Foundations_HashBidAuction

open Cslib Foundations Foundations.HashBidAuction 

theorem solution {ID C R : Type} [DecidableEq C] (H : ℕ × R → C) (board : List (Entry ID C R)) (id : ID) (m : ℕ) :
    (id,m) ∈ tally H board ↔
      (∃ e ∈ board, accepted H e = some (id,m)) ∧
      (∀ e ∈ board, ∀ i n, accepted H e = some (i,n) → n ≤ m) := wins H board id m
