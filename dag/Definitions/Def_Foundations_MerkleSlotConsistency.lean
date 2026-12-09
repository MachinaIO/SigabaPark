import Definitions.Def_Foundations_MerkleSlotRequests

/-! # Consistency of forwarded indexed signatures on distinct leaves

For a completed transcript, every earlier forwarded request can be charged
to a signed input under the final public-key table. Its first-visit ordinal
stays fixed after the request. This proves that two requests with the same
index under the planted key carry identical messages whenever the leaf
nonces do not repeat on different messages. -/
namespace Foundations.MerkleSlotConsistency
open IndexedSignatureTree MerkleTreePlantedNode MerkleSlotRequests
variable {I W K : Type} [DecidableEq I]

def calls (pub : ℕ → K) (serial : K → W) (g : ℕ) (past : List (List I × W))
    (p : List I) (m : W) :=
  let seen := order (past++[(p,m)])
  selected g seen (entries (fun v => pub (seen.idxOf v)) serial m [] p)

def forwarded (pub : ℕ → K) (serial : K → W) (g : ℕ) (log : List (List I × W))
    (i : I) (w : W) : Prop :=
  ∃ past p m later, log=past++[(p,m)]++later ∧ (i,w)∈calls pub serial g past p m

theorem final_charge (pub : ℕ → K) (serial : K → W) (g : ℕ) (log : List (List I × W))
    (i : I) (w : W) (h : forwarded pub serial g log i w) :
    ∃ v ∈ order log, (order log).idxOf v=g ∧
      issued (fun u => (pub ((order log).idxOf u),())) serial log v i w := by
  obtain ⟨past,p,m,later,rfl,hh⟩ := h
  let prefixLog := past++[(p,m)]
  let seen := order prefixLog
  have hc := charged (fun v => pub (seen.idxOf v)) serial m p g seen i w hh
  obtain ⟨v,hg,hv,⟨row,hr,hi⟩⟩ := hc
  simp only [List.mem_singleton] at hr; subst row
  have here (a : Node I) (ha : a ∈ touched [] p) : a ∈ visited prefixLog := by
    simp [visited,prefixLog,ha]
  have laterMem : (p,m) ∈ prefixLog++later := by simp [prefixLog]
  have hv' : v ∈ order (prefixLog++later) := by simp [order,prefixLog,hv]
  refine ⟨v,hv',(stable prefixLog later v (here v hv)).trans hg,(p,m),laterMem,?_⟩
  rcases hi with h|⟨tail,hn,ht,hw⟩
  · exact Or.inl h
  · refine Or.inr ⟨tail,hn,ht,?_⟩
    change p=v++i::tail at ht
    cases tail with
    | nil => contradiction
    | cons j rest =>
      have hc' : v++[i] ∈ touched [] p := by
        rw [ht]; simpa [List.append_assoc] using visits ([] : Node I) (v++[i]) j rest
      change w=serial (pub ((order (prefixLog++later)).idxOf (v++[i])))
      rw [stable prefixLog later _ (here _ hc')]
      exact hw

theorem compatible (pub : ℕ → K) (serial : K → W) (g d : ℕ) (log : List (List I × W))
    (depth : ∀ e∈log,e.1.length=d)
    (unique : ∀ e∈log,∀ e'∈log,e.1=e'.1 → e.2=e'.2)
    (i : I) (x y : W) (hx : forwarded pub serial g log i x) (hy : forwarded pub serial g log i y) :
    x=y := by
  obtain ⟨v,hv,ho,hi⟩ := final_charge pub serial g log i x hx
  obtain ⟨v',_,ho',hi'⟩ := final_charge pub serial g log i y hy
  have hvv := (List.idxOf_inj hv).mp (ho.trans ho'.symm)
  subst v'
  exact consistent_index _ serial log d depth unique v i x y hi hi'

theorem fresh (pub : ℕ → K) (serial : K → W) (g : ℕ) (log : List (List I × W))
    (v : List I) (hv : v∈order log) (hg : (order log).idxOf v=g) (i : I) (w : W)
    (hn : ¬issued (fun u => (pub ((order log).idxOf u),())) serial log v i w) :
    ¬forwarded pub serial g log i w := by
  intro hh
  obtain ⟨u,_,hu,hi⟩ := final_charge pub serial g log i w hh
  have eq := (List.idxOf_inj hv).mp (hg.trans hu.symm)
  exact hn (eq ▸ hi)

end Foundations.MerkleSlotConsistency
