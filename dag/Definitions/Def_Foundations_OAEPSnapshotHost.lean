import Definitions.Def_Foundations_OAEPSnapshotRead
import Definitions.Def_Foundations_ROMKDFRecorder
/-! # Terminal extraction of the complete shared ROM cache
The output includes every valid sampled address and its actual raw answer
from a single run. The output bound follows from the real machine clock,
even on executions with repeated or malformed queries. -/
namespace Foundations.OAEPSnapshotHost
open Cslib SigabaNeo Turing ROM ROMKDF CacheEncoding GGM GGMHM Cascade.RedLookup
def cap (h : ROM.Params) (t : ℕ) := t*(2*entryCap h+1)
noncomputable def wrapped (h : ROM.Params) (A : Machine 1) :=
  OutQ.outQuery (ThresholdOracleClock.machine A) (cap h A.time)
noncomputable def host (h : ROM.Params) (N T : ℕ) (q : Fin 2 × Word) (s : ROM.State) :=
  if q.1=0 then BoundedHost.hash h N q.2 s else PMF.pure ((cache s).take (cap h T),s)

theorem fits (h : ROM.Params) (A : Machine 1) (x : Word) (r : Word × ROM.State)
    (hr : r ∈ (A.runWith (fun q => ROM.hash h true q.2) x empty).support) :
    (cache r.2).length ≤ cap h A.time := by
  let ok := fun s : ROM.State => ∀ e∈s.table,e.1.length≤h.maxInput ∧ e.2.length=h.outLen
  have step (q : Fin 1 × Word) (s : ROM.State) (hs : ok s) (z : Word × ROM.State)
      (hz : z∈(ROM.hash h true q.2 s).support) : ok z.2 ∧ z.2.table.length≤s.table.length+1 := by
    by_cases valid : q.2.length≤h.maxInput
    · cases old : s.table.lookup q.2 with
      | none =>
        rw [hash_fresh _ _ _ _ valid old] at hz
        obtain ⟨raw,hraw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        have len := BitString.length_of_mem_support_uniformList hraw
        constructor
        · intro e he
          rcases List.mem_cons.mp he with rfl|old
          · exact ⟨valid,len⟩
          · exact hs _ old
        · exact le_rfl
      | some v =>
        rw [hash_hit _ _ _ _ _ valid old,PMF.mem_support_pure_iff] at hz
        subst z;exact ⟨hs,Nat.le_succ _⟩
    · simp [ROM.hash,valid] at hz
      subst z;exact ⟨hs,Nat.le_succ _⟩
  obtain ⟨hb,hc⟩ := final_mono _ (fun s : ROM.State => s.table.length) ok step A x empty
    (by simp [ok,empty]) r hr
  have rows : ∀ e∈entries r.2,EntOK (entryCap h) e := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨hl,hw⟩ := hb v hv
    unfold EntOK encE entryCap
    rw [PRFMAC.length_three];simp only [List.length_singleton];omega
  apply (length_tableWord _ _ rows).trans
  apply Nat.mul_le_mul_right
  simpa [entries,empty] using hc

theorem law (h : ROM.Params) (A : Machine 1) (x : Word) :
    ((wrapped h A).runWith (host h (A.time+1) A.time) x empty).map Prod.fst =
      (A.runWith (fun q => ROM.hash h true q.2) x empty).map (fun z => cache z.2) := by
  let J := host h (A.time+1) A.time
  have h0 : (fun q : Fin 1 × Word => J (q.1.castSucc,q.2)) = fun q => BoundedHost.hash h (A.time+1) q.2 := by
    funext q;rcases q with ⟨o,w⟩;obtain rfl : o=0 := Subsingleton.elim ..;rfl
  have last (x : Word) (st : ROM.State) : J (Fin.last 1,x) st=PMF.pure ((cache st).take (cap h A.time),st) := rfl
  rw [wrapped,OutQ.runWith_outQuery _ _ J _ _ (by rw [h0];exact ThresholdOracleClock.halts A _ x empty)
    (by intro w s r hr;rw [last,PMF.mem_support_pure_iff] at hr;subst r;exact List.length_take_le ..),
    h0,ThresholdOracleClock.law,BoundedHost.hash_law,PMF.map_bind,PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [last,PMF.pure_map,List.take_of_length_le (fits _ _ _ _ hr)];rfl

theorem cost (h : ROM.Params) (A : Machine 1) :
    (wrapped h A).cost≤(cap h A.time+29)*(2*(A.time+2)^2*A.cost) :=
  (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A))
end Foundations.OAEPSnapshotHost
