import Definitions.Def_Foundations_CHKHybrid

namespace Foundations.CHKTranscript
variable {I C S M K : Type} [DecidableEq I] [DecidableEq C] [DecidableEq S]
variable (t : Setup I C S M K) (dummy : M)
def embedded (p : Multi I C S M) (n j : ℕ) (ban : List (Env I C S)) : Tape I C S M K where
  vk := t.keys (n+j)
  verify := t.verify
  extract := t.extract
  dec := t.dec
  enc := t.enc (n+j)
  sign := t.sign (n+j)
  adversary := pre t dummy p n j ban

theorem pre_law (p : Multi I C S M) (n j : ℕ) (ban : List (Env I C S)) (b : Bool) :
    out (embedded t dummy p n j ban) b false = hybrid t p n (j+b.toNat) ban := by
  induction p generalizing n j ban with
  | stop x => rfl
  | openCt e f ih =>
    by_cases he : e ∈ ban
    · simpa only [out,embedded,play,pre,he,ite_true,hybrid] using ih none n j ban
    · simpa only [out,embedded,play,pre,he,Bool.false_eq_true,ite_false,run,real_none,hybrid] using ih (decrypt t e) n j ban
  | encrypt ms f ih =>
    cases j with
    | zero =>
      simp only [out,embedded,play,pre,run,hybrid,Nat.add_zero,Nat.zero_add,Bool.false_eq_true,ite_false]
      cases b <;> simp [issue,challenge,Bool.toNat]
      · exact after_law t _ _ _ (issue t n false ms)
      · exact after_law t _ _ _ (issue t n true ms)
    | succ j =>
      have plus : n+(j+1) = (n+1)+j := by omega
      have pos : 0<j+1+b.toNat := by omega
      have sub : j+1+b.toNat-1 = j+b.toNat := by omega
      simpa only [out,embedded,play,pre,Bool.false_eq_true,ite_false,hybrid,pos,decide_true,sub,plus] using
        ih (issue t n true ms) (n+1) j (issue t n true ms::ban)

def bounded : Multi I C S M → ℕ → Prop
  | .stop _,_ => True
  | .openCt _ f,q => ∀ x, bounded (f x) q
  | .encrypt _ f,q => 0<q ∧ ∀ e, bounded (f e) (q-1)

/-- With at most Q encryption calls, the cut at Q uses the right plaintext
for every challenge, even when a branch stops early. -/
theorem all_right (p : Multi I C S M) (n q u : ℕ) (h : bounded p q) (hu : q ≤ u) (ban : List (Env I C S)) :
    hybrid t p n q ban = hybrid t p n u ban := by
  induction p generalizing n q u ban with
  | stop => rfl
  | openCt e f ih => exact ih _ _ _ _ (h _) hu _
  | encrypt ms f ih =>
    obtain ⟨hq,ht⟩ := h
    have hpos : 0<u := by omega
    simp only [hybrid,hq,hpos,decide_true]
    apply ih _ _ _ _ (ht _) (by omega)
end Foundations.CHKTranscript
