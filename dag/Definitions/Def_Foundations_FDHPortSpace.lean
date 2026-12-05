import Definitions.Def_Foundations_FDHBoundedPort

/-! # Space and output budgets for native bounded TDP inversion
The countdown never grows and a planted message fits the oracle input
bound. Only keys, the challenge, the bounded root cache and unary counters
occupy the private tapes. Adversarial and signing logs are logical state. -/
namespace Foundations.FDHPortSpace
open SigabaNeo Cslib ROM FDHRuntimePhase FDHCacheCapacity FDHDynamicSlot FDHRuntimeWires
open ROMKDF.CacheEncoding
def PhaseBound (h : ROM.Params) (j : ℕ) : Phase → Prop
  | .waiting k => k≤j
  | .failed => True
  | .planted m => m.length≤h.maxInput
def Good (h : ROM.Params) (N j : ℕ) (s : Store) := Valid h N s ∧ PhaseBound h j s.1
theorem first (h : ROM.Params) (N j : ℕ) : Good h N j (.waiting j,empty) := ⟨initial ..,Nat.le_refl _⟩
theorem survives (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word) (N j : ℕ)
    (q : Fin 2 × Word) (s : Store) (ok : Good h N j s) (r : Word × Store)
    (hr : r∈(capped h allow f y N q s).support) : Good h N j r.2 := by
  refine ⟨keep h allow f y N q s ok.1 r hr,?_⟩
  unfold capped at hr
  split at hr
  · obtain ⟨p,s⟩ := s
    cases p with
    | failed => simp [FDHDynamicSlot.host] at hr;subst r;trivial
    | planted m => obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;exact ok.2
    | waiting k => cases k with
      | succ k =>
        obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        exact Nat.le_trans (Nat.le_succ k) ok.2
      | zero =>
        simp only [FDHDynamicSlot.host] at hr
        split at hr
        next valid => rw [PMF.mem_support_pure_iff] at hr;subst r;exact valid.2.1
        next => rw [PMF.mem_support_pure_iff] at hr;subst r;trivial
  · rw [PMF.mem_support_pure_iff] at hr;subst r;exact ok.2
def cap (h : ROM.Params) (N j U : ℕ) := 2*(U+h.outLen+1+j+h.maxInput+N*(2*entryCap h+1)+N)+6
theorem size (h : ROM.Params) (N j U : ℕ) (s : Store) (ok : Good h N j s)
    (src y : Word) (u : src.length≤U) (img : y.length≤h.outLen) :
    (FDHCacheController.record src y N s).length≤cap h N j U := by
  have tab := bytes h N s ok.1
  have tag : (tagP s.1).length≤1 := by cases s.1 <;> simp [tagP]
  have phase : (dataP s.1).length≤j+h.maxInput := by
    have o := ok.2
    cases eq : s.1 with
    | failed => simp [dataP]
    | waiting k => simp [eq,PhaseBound] at o;simp [dataP];omega
    | planted m => simp [eq,PhaseBound] at o;simp [dataP];omega
  simp [FDHCacheController.record,cap,GGM.length_encodeTuple',unary]
  omega
end Foundations.FDHPortSpace
