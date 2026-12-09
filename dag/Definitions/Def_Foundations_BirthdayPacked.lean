import Definitions.Def_Foundations_BirthdaySearchMachine
import Definitions.Def_Foundations_DistinctDigestSampler

namespace Foundations.BirthdayPacked
open SigabaNeo BirthdayRecordTape BirthdaySearchMachine Cslib.Probability.PMF

def pack {n t : ℕ} (H : (Fin n → Bool) → Fin t → Bool) :
    {k : ℕ} → (Fin k → Fin n → Bool) → W
  | 0, _ => []
  | _+1, v => List.ofFn (v 0) ++ (List.ofFn (H (v 0)) ++ pack H (Fin.tail v))

theorem length_pack {n t k : ℕ} (H : (Fin n → Bool) → Fin t → Bool)
    (v : Fin k → Fin n → Bool) : (pack H v).length = k*(n+t) := by
  induction k with
  | zero => simp [pack]
  | succ k ih => simp [pack,ih,Nat.succ_mul]; omega

theorem project {n t k : ℕ} (H : (Fin n → Bool) → Fin t → Bool)
    (v : Fin k → Fin n → Bool) (i : Fin k) :
    msg (pack H v) n t i = List.ofFn (v i) ∧ dig (pack H v) n t i = List.ofFn (H (v i)) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have split (a b : W) : (a++b).take a.length = a ∧ (a++b).drop a.length = b := by simp
      have m := split (List.ofFn (v 0)) (List.ofFn (H (v 0)) ++ pack H (Fin.tail v))
      have d := split (List.ofFn (H (v 0))) (pack H (Fin.tail v))
      simp only [List.length_ofFn] at m d
      simpa only [msg,dig,pack,Fin.val_zero,Nat.zero_mul,List.drop_zero,m.2] using And.intro m.1 d.1
    · have dropEq : (pack H v).drop (j.succ.val*(n+t)) =
          (pack H (Fin.tail v)).drop (j.val*(n+t)) := by
        rw [pack,Fin.val_succ,Nat.succ_mul,show j.val*(n+t)+(n+t) = n+(t+j.val*(n+t)) by omega]
        simp only [List.drop_append, List.length_ofFn]
        rw [List.drop_eq_nil_of_le (by simp),List.drop_eq_nil_of_le (by simp)]
        simp
      simpa only [msg,dig,dropEq,Fin.tail] using ih (Fin.tail v) j

def winning {n t : ℕ} (H : (Fin n → Bool) → Fin t → Bool) (w : W) : Prop :=
  ∃ a b, a ≠ b ∧ H a = H b ∧ w = encodeTuple [List.ofFn a,List.ofFn b]

theorem extracts {n t k : ℕ} (H : (Fin n → Bool) → Fin t → Bool)
    (v : Fin k → Fin n → Bool) (h : DistinctDigest.collision H v) :
    winning H (select n t (pack H v) (pairs k) []) := by
  obtain ⟨i,j,hd,he⟩ := h
  have acc (a b : Fin k) (hne : v a ≠ v b) (heq : H (v a) = H (v b)) :
      accept (pack H v) n t a b := by
    rw [accept,(project H v a).1,(project H v b).1,(project H v a).2,(project H v b).2]
    exact ⟨congrArg List.ofFn heq,fun eq => hne (List.ofFn_injective eq)⟩
  have hx : ∃ e ∈ pairs k, accept (pack H v) n t e.1 e.2 := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact ⟨(i,j),(mem_pairs ..).mpr ⟨hij,j.isLt⟩,acc i j hd he⟩
    · exact (hd rfl).elim
    · exact ⟨(j,i),(mem_pairs ..).mpr ⟨hji,i.isLt⟩,acc j i hd.symm he.symm⟩
  obtain ⟨a,b,hm,ha,hw⟩ := chosen n t _ _ [] hx
  obtain ⟨hab,hb⟩ := (mem_pairs ..).mp hm
  let l : Fin k := ⟨a,hab.trans hb⟩
  let r : Fin k := ⟨b,hb⟩
  have pl := project H v l
  have pr := project H v r
  change _ = _ ∧ _ ≠ _ at ha
  change msg _ _ _ a = _ ∧ dig _ _ _ a = _ at pl
  change msg _ _ _ b = _ ∧ dig _ _ _ b = _ at pr
  rw [pl.2,pr.2,pl.1,pr.1] at ha
  exact ⟨v l,v r,fun eq => ha.2 (congrArg List.ofFn eq),List.ofFn_injective ha.1,
    by simpa only [pl.1,pr.1] using hw⟩

end Foundations.BirthdayPacked
