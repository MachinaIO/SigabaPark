import Definitions.Def_Foundations_OPRFOneMoreScore

/-! # Legality of the receiver reduction's one-more DH output
An input is assigned a challenge at its first appearance at either hash port.
Inductively, every proposed index is in range at the end of the target game. -/
namespace Foundations.OPRFOneMoreClient
open Cslib Cslib.Probability.PMF
variable {X G Y : Type} [DecidableEq X] [DecidableEq G]

def Covered (s : Cache X G Y) := ∀ z ∈ s.second, z.1.1 ∈ inputs s

private theorem first_ok (s : Cache X G Y) (hs : Covered s) (U : PMF G) (x : X)
    (r : G × Cache X G Y) (hr : r ∈ (firstLaw U s x).support) :
    Covered r.2 ∧ x ∈ inputs r.2 := by
  unfold firstLaw at hr
  cases h : s.first.lookup x with
  | none =>
    rw [h] at hr
    obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact ⟨fun z hz => by simpa [inputs,putFirst] using Or.inl (b := z.1.1=x) (hs z hz),
      by simp [inputs,putFirst]⟩
  | some v =>
    rw [h,PMF.mem_support_pure_iff] at hr
    subst r
    obtain ⟨pre,post,e,_⟩ := List.lookup_eq_some_iff.mp h
    exact ⟨hs,by simp [inputs,e]⟩

private theorem second_ok (s : Cache X G Y) (hs : Covered s) (V : PMF Y) (x : X) (w : G)
    (hx : x ∈ inputs s) (r : Y × Cache X G Y) (hr : r ∈ (secondLaw V s x w).support) : Covered r.2 := by
  unfold secondLaw at hr
  cases h : s.second.lookup (x,w) with
  | none =>
    rw [h] at hr
    obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    intro z hz
    rcases List.mem_cons.mp hz with rfl|old
    · exact hx
    · exact hs z old
  | some y => rw [h,PMF.mem_support_pure_iff] at hr; exact hr ▸ hs

theorem coverage (U : PMF G) (V : PMF Y) (power : G → G) (P : Receiver X G Y)
    (s : Cache X G Y) (n : ℕ) (hs : Covered s) (r : Cache X G Y × ℕ)
    (hr : r ∈ (source U V power P s n).support) : Covered r.1 := by
  induction P generalizing s n with
  | done => rw [source,PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
  | sender v k ih => exact ih _ _ _ hs hr
  | coin k ih =>
    obtain ⟨b,_,hb⟩ := (PMF.mem_support_bind_iff ..).mp hr
    exact ih b _ _ hs hb
  | first x k ih =>
    obtain ⟨z,hz,hh⟩ := (PMF.mem_support_bind_iff ..).mp hr
    exact ih z.1 _ _ (first_ok _ hs _ x _ hz).1 hh
  | second x w k ih =>
    obtain ⟨z,hz,hh⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨t,ht,hh⟩ := (PMF.mem_support_bind_iff ..).mp hh
    obtain ⟨hc,hx⟩ := first_ok _ hs _ x _ hz
    exact ih t.1 _ _ (second_ok _ hc _ _ _ hx _ ht) hh

theorem legal (U : PMF G) (V : PMF Y) (power : G → G) (P : Receiver X G Y)
    (r : Finset (ℕ × G) × Ledger G) (hr : r ∈ (target U V power (compile P {}) {}).support) :
    ∀ z ∈ r.1, z.1 < r.2.challenges.length := by
  rw [show target U V power (compile P {}) {} = _ from exact_law U V power P {} 0] at hr
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  have hc := coverage U V power P {} 0 (by simp [Covered]) z hz
  intro a ha
  change a ∈ pairs z.1 at ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  simpa [view,inputs] using List.idxOf_lt_length_of_mem (hc t ht)

end Foundations.OPRFOneMoreClient
