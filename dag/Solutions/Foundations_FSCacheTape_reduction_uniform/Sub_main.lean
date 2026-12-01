import Definitions.Def_Foundations_FSCacheTape

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution : ∃ K : ℕ, ∀ (h : ROM.Params) (pub : Bool) (m n : ℕ) (s : ROM.State) (x : ROM.Word),
    x.length ≤ h.maxInput → s.table.length ≤ m → h.outLen ≤ n → x.length ≤ n → (FSCacheTape.wire s.table).length ≤ n →
    (FSCacheTape.machine m n h.outLen).cost ≤ K*(400*(m+1)*(32*(n+1)+1)+3*h.outLen)^2 ∧
    (FSCacheTape.machine m n h.outLen).run (encodeTuple [x,FSCacheTape.wire s.table]) =
      (ROM.hash h pub x s).map (fun r => encodeTuple [r.1,FSCacheTape.wire r.2.table]) := by
  refine ⟨GGMHM.KM,?_⟩
  intro h pub m n s x valid hm hn hx ht
  exact ⟨FSCacheTape.cost m n h.outLen,FSCacheTape.hash_law h pub m n s x valid hm hn hx ht⟩
