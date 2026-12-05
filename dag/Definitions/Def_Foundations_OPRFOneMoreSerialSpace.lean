import Definitions.Def_Foundations_OPRFOneMoreSerialInvariant

/-! # Public workspace and fuel invariants for the serialized one-more transcript
The remaining instruction count bounds future ticket consumption. Cached entries and
the complete answer journal fit inside a workspace fixed before the receiver starts. -/
namespace Foundations.OPRFOneMoreSerialSpace
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreHashTransaction
open OPRFOneMoreCacheCapacity OPRFOneMoreSerialInvariant OPRFOneMoreCacheTapes
open OPRFOneMoreBankExecution OPRFOneMoreDriverPorts FSCacheTape OPRFOneMoreOutputTape
variable {G : Type} [DecidableEq G]

structure Frame (G : Type) where
  tab : Table
  cache : Cache Word G Word
  bank : List G
  ledger : Ledger G

def raw (C : Codec G Word) (f : Frame G) := (store C f.tab f.cache f.bank,f.ledger)
def typed (f : Frame G) := (f.cache,f.bank,f.ledger)
def alloc (C : Codec G Word) (f : Frame G) (x : Word) (g : G) (gs : List G) :=
  let r := next C f.cache f.tab x g gs
  (r.group, (⟨r.table,r.cache,r.bank,f.ledger⟩ : Frame G))

structure Fits (C : Codec G Word) (K t : ℕ) (f : Frame G) : Prop where
  valid : Valid C f.tab f.cache f.bank f.ledger
  first : f.cache.first.length+t≤K
  second : f.cache.second.length+t≤K
  left : t≤f.bank.length
  bankMax : f.bank.length≤K
  tabRows : ∀ e∈f.tab,e.1.length≤4*K+2 ∧ e.2.length≤4*K+2
  digRows : ∀ e∈f.cache.second,e.1.1.length≤K ∧ e.2.length≤K

def capacity (K : ℕ) := 1000*(limit K+1)

theorem initial (C : Codec G Word) (K t : ℕ) (xs : List G) (eq : xs.length=t) (ht : t≤K) :
    Fits C K t ⟨[],{},xs,⟨xs,0⟩⟩ :=
  ⟨OPRFOneMoreSerialInvariant.initial C xs,by change 0+t≤K;omega,by change 0+t≤K;omega,eq.ge,eq.le.trans ht,by simp,by simp⟩

theorem weaken (C : Codec G Word) (K t : ℕ) (f : Frame G) (h : Fits C K (t+1) f) :
    Fits C K t f :=
  { h with first := by have := h.first;omega
           second := by have := h.second;omega
           left := by have := h.left;omega }

theorem space (C : Codec G Word) (K t : ℕ) (f : Frame G) (h : Fits C K t f)
    (width : ∀ v,(C.group v).length≤K) :
    (wire f.tab).length≤limit K ∧ (wire (secondTable C.group f.cache)).length≤limit K ∧
    ∀ a, a.length≤K → (encodeTuple [(raw C f).1,a]).length≤capacity K ∧
      (encodeTuple [a,(raw C f).1]).length≤capacity K := by
  have h₁ : f.cache.first.length≤K := by have := h.first;omega
  have h₂ : f.cache.second.length≤K := by have := h.second;omega
  have ta := table_width K f.tab (h.valid.count.le.trans h₁) h.tabRows
  have di := digest_width K C.group f.cache h₂ width h.digRows
  have out := journal_width K C f.cache h₁ h₂ width
  have bw := Glue.length_encodeTuple_le (f.bank.map C.group) K (by
    intro z hz;obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz;exact width v)
  rw [List.length_map] at bw
  have hb : (words C f.bank).length≤limit K := bw.trans ((Nat.mul_le_mul_right _ h.bankMax).trans (by unfold limit;nlinarith))
  have small : K≤limit K := by unfold limit;nlinarith
  refine ⟨ta,di,?_⟩
  intro a ha
  simp only [raw,store,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,unary,List.length_replicate,capacity,Nat.add_zero]
  constructor <;> omega

theorem allocated (C : Codec G Word) (K t : ℕ) (f : Frame G) (h : Fits C K (t+1) f)
    (width : ∀ v,(C.group v).length≤K) (x : Word) (hx : x.length≤K) (g : G) (gs : List G) (bank : f.bank=g::gs) :
    let f' := (alloc C f x g gs).2
    Fits C K t f' ∧ x∈inputs f'.cache ∧ f'.cache.second.length+t+1≤K := by
  intro z
  have v := h.valid
  rw [bank] at v
  obtain ⟨valid,key,rest⟩ := allocate C _ _ x g gs _ v
  have a := h.first;have b := h.second;have l := h.left;have top := h.bankMax
  rw [bank,List.length_cons] at l top
  cases hit : f.cache.first.lookup x with
  | none =>
    simp only [z,alloc,next,hit] at *
    refine ⟨⟨valid,?_,?_,?_,?_,?_,h.digRows⟩,key,?_⟩
    · simpa [putFirst,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using a
    · change f.cache.second.length+t≤K;omega
    · change t≤gs.length;omega
    · change gs.length≤K;omega
    · intro e he
      rcases List.mem_cons.mp he with rfl|old
      · have hw := width g
        simp [groupEntry,unary,PRFMAC.length_two];omega
      · exact h.tabRows e old
    · exact b
  | some y =>
    simp only [z,alloc,next,hit] at *
    refine ⟨⟨valid,by change f.cache.first.length+t≤K;omega,by change f.cache.second.length+t≤K;omega,by change t≤(g::gs).length;simp;omega,by simpa using top,h.tabRows,h.digRows⟩,key,b⟩

section
local instance : BEq Word := instBEqOfDecidableEq

theorem inserted (C : Codec G Word) (K t : ℕ) (f : Frame G) (h : Fits C K t f)
    (x : Word) (g : G) (hx : x.length≤K) (inside : x∈inputs f.cache)
    (room : f.cache.second.length+t+1≤K) (ell : ℕ) (le : ell≤K)
    (z : Word × Cache Word G Word) (hz : z∈(secondLaw (uniformWord ell) f.cache x g).support) :
    Fits C K t {f with cache:=z.2} := by
  have v := digest C _ _ _ _ h.valid x g _ inside z hz
  unfold OPRFOneMoreClient.secondLaw at hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact h
  · obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    refine ⟨v,h.first,?_,h.left,h.bankMax,h.tabRows,?_⟩
    · simpa [putSecond,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room
    · intro e he;rcases List.mem_cons.mp he with rfl|old
      · exact ⟨hx,(SchnorrID.mem_support_uniformWord hy).le.trans le⟩
      · exact h.digRows e old
end
end Foundations.OPRFOneMoreSerialSpace
