import Definitions.Def_Foundations_ROMKDFBoundedHost
import Definitions.Def_Foundations_Cascade_RedLookup

/-! # Canonical words for the KDF oracle cache
The cache stores an explicit presence tag, so an empty cached digest can be distinguished
from a fresh coordinate. A separate log includes every query, even malformed and repeated
ones. The remaining call budget is unary. -/
namespace Foundations.ROMKDF.CacheEncoding
open SigabaNeo Cslib ROM GGM GGMHM Cascade.RedLookup Turing SigabaNeo.Tape.Prog

def entries (s : State) : VTable := s.table.map fun e => (e.1,false,e.2)
def cache (s : State) := tableWord (entries s)
def log (s : State) := encodeTuple s.publicLog
def enc (N : ℕ) (s : State) := encodeTuple [cache s,log s,unary (N-s.publicLog.length)]
def entryCap (h : ROM.Params) := 2*h.maxInput+2*h.outLen+6
def storeCap (h : ROM.Params) (N L : ℕ) :=
  2*(N*(2*entryCap h+1))+2*(N*(2*L+1))+2*N+3

theorem query (s : State) (w : Word) : lookV (entries s) w =
    (s.table.lookup w).map (fun v => (false,v)) := by
  unfold lookV entries
  induction s.table with
  | nil => simp [List.lookup]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    by_cases eq : x=w
    · subst x; simp [List.lookup,List.find?_cons]
    · have b : (w == x)=false := by simpa using Ne.symm eq
      simp [List.lookup,List.find?_cons,b,eq] at ih ⊢; exact ih

theorem good_entries (h : ROM.Params) (N L : ℕ) (s : State) (ok : BoundedHost.Good h N L s) :
    ∀ e ∈ entries s, EntOK (entryCap h) e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨hx,hy⟩ := ok.2.2.2 v hv
  unfold EntOK encE entryCap
  rw [PRFMAC.length_three]
  simp only [List.length_singleton]; omega

theorem size (h : ROM.Params) (N L : ℕ) (s : State) (ok : BoundedHost.Good h N L s) :
    (enc N s).length ≤ storeCap h N L := by
  have tab := length_tableWord _ _ (good_entries h N L s ok)
  have count : (entries s).length ≤ N := by simpa [entries] using ok.2.2.1.trans ok.1
  have hc := tab.trans (Nat.mul_le_mul_right _ count)
  have per (xs : List Word) (hx : ∀ x ∈ xs, x.length ≤ L) :
      (encodeTuple xs).length ≤ xs.length*(2*L+1) := by
    induction xs with
    | nil => simp [encodeTuple_nil]
    | cons a t ih =>
      have hl := hx a (List.mem_cons_self ..)
      have ht := ih (fun x h => hx x (List.mem_cons_of_mem _ h))
      simp only [encodeTuple_cons,List.length_append,length_frame,List.length_cons,Nat.add_mul,one_mul]
      omega
  have hl := (per s.publicLog ok.2.1).trans (Nat.mul_le_mul_right _ ok.1)
  unfold enc cache log storeCap
  rw [PRFMAC.length_three]
  simp only [unary,List.length_replicate]; omega

def room (h : ROM.Params) (N L : ℕ) := 100*(storeCap h N L+L+h.maxInput+h.outLen+N+2)

theorem encoding_record (N : ℕ) (s : State) (q : Word) :
    enc N (record true s q) = encodeTuple
      [cache s,MultiTapeTM.frame q++log s,(unary (N-s.publicLog.length)).tail] := by
  simp [enc,cache,entries,log,record,encodeTuple_cons,unary,List.tail_replicate,Nat.sub_add_eq]

theorem encoding_fresh (N : ℕ) (s : State) (q v : Word) :
    enc N (program (record true s q) q v) = encodeTuple
      [MultiTapeTM.frame (encE (q,false,v))++cache s,MultiTapeTM.frame q++log s,
        (unary (N-s.publicLog.length)).tail] := by
  simp [enc,cache,entries,log,tableWord,record,program,encodeTuple_cons,unary,List.tail_replicate,Nat.sub_add_eq]

end Foundations.ROMKDF.CacheEncoding
