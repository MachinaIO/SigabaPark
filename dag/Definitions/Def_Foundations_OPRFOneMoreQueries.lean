import Definitions.Def_Foundations_OPRFOneMoreLegal
/-! # Query overhead of the one-more DH reduction
The target calls its host at most once per receiver request. Private coin tosses and
local independent second-hash samples do not spend any one-more DH queries. -/
namespace Foundations.OPRFOneMoreClient
open Cslib
variable {X G Y : Type} [DecidableEq X] [DecidableEq G]

inductive Budget : Receiver X G Y → ℕ → Prop
  | done (t) : Budget .done t
  | coin {k t} (h : ∀ b, Budget (k b) t) : Budget (.coin k) t
  | first {x k t} (h : ∀ a, Budget (k a) t) : Budget (.first x k) (t+1)
  | second {x w k t} (h : ∀ y, Budget (k y) t) : Budget (.second x w k) (t+1)
  | sender {v k t} (h : ∀ w, Budget (k w) t) : Budget (.sender v k) (t+1)

private theorem first_len (s : Cache X G Y) (U : PMF G) (x : X)
    (r : G × Cache X G Y) (hr : r ∈ (firstLaw U s x).support) :
    r.2.first.length ≤ s.first.length+1 := by
  unfold firstLaw at hr
  split at hr
  · rw [PMF.mem_support_pure_iff] at hr; subst r; simp
  · obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simp [putFirst]

private theorem second_len (s : Cache X G Y) (V : PMF Y) (x : X) (w : G)
    (r : Y × Cache X G Y) (hr : r ∈ (secondLaw V s x w).support) :
    r.2.first.length = s.first.length := by
  unfold secondLaw at hr
  split at hr
  · rw [PMF.mem_support_pure_iff] at hr; exact hr ▸ rfl
  · obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr; rfl

private theorem source_cost (U : PMF G) (V : PMF Y) (power : G → G) (P : Receiver X G Y) (t : ℕ)
    (b : Budget P t) (s : Cache X G Y) (n : ℕ) (r : Cache X G Y × ℕ)
    (hr : r ∈ (source U V power P s n).support) :
    r.1.first.length+r.2 ≤ s.first.length+n+t := by
  induction b generalizing s n with
  | done => rw [source,PMF.mem_support_pure_iff] at hr; subst r; simp
  | coin _ ih =>
    obtain ⟨v,_,hv⟩ := (PMF.mem_support_bind_iff ..).mp hr
    exact ih v _ _ hv
  | sender _ ih => exact (ih _ _ _ hr).trans (by omega)
  | @first x k t _ ih =>
    obtain ⟨v,hv,hh⟩ := (PMF.mem_support_bind_iff ..).mp hr
    have a := ih v.1 _ _ hh
    have b := first_len s U x v hv
    omega
  | @second x w k t _ ih =>
    obtain ⟨v,hv,hh⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨y,hy,hh⟩ := (PMF.mem_support_bind_iff ..).mp hh
    have a := ih y.1 _ _ hh
    have b := first_len s U x v hv
    have c := second_len v.2 V x w y hy
    omega

theorem target_cost (U : PMF G) (V : PMF Y) (power : G → G) (P : Receiver X G Y) (t : ℕ)
    (b : Budget P t) (r : Finset (ℕ × G) × Ledger G)
    (hr : r ∈ (target U V power (compile P {}) {}).support) :
    r.2.challenges.length+r.2.solves ≤ t := by
  rw [show target U V power (compile P {}) {} = _ from exact_law U V power P {} 0] at hr
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  simpa [view] using source_cost U V power P t b {} 0 z hz

end Foundations.OPRFOneMoreClient
