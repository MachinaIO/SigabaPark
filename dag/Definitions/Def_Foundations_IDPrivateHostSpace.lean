import Definitions.Def_Foundations_IDPrivateEvolution
import Definitions.Def_Foundations_IDPrivateArrayLaw
/-! # Reachable state of the marked identification challenger
The marked local row stays vacant. Other local verifiers follow the public
phase and retain at most one private register each. -/
namespace Foundations.IDPrivateHostSpace
open SigabaNeo Cslib IDRepeatedHost IDPrivateProjection
def Inv {r : ℕ} (I : Impl ID.sig) (j : Fin r) (s : State r) :=
  s.2 j={} ∧ (∀ k,IDPrivateEvolution.Inv I (s.2 k)) ∧
  ∀ k,k≠j → (s.2 k).impersonating=s.1
noncomputable def begin {r : ℕ} (j : Fin r) (s : State r) : State r :=
  (true,Function.update (fun k => beginSlot (s.2 k)) j {})
theorem fresh {r : ℕ} (I : Impl ID.sig) (j : Fin r) : Inv I j (initial r) :=
  ⟨rfl,fun _ => IDPrivateEvolution.empty I,fun _ _ => rfl⟩
theorem started {r : ℕ} (I : Impl ID.sig) (j : Fin r) (s : State r) (h : Inv I j s) : Inv I j (begin j s) := by
  refine ⟨by simp [begin],?_,?_⟩
  · intro k
    by_cases e : k=j
    · subst k;simpa [begin] using IDPrivateEvolution.empty I
    · simpa [begin,Function.update_of_ne e] using IDPrivateEvolution.beginSlot I (s.2 k) (h.2.1 k)
  · intro k ne;simp [begin,Function.update_of_ne ne,beginSlot]
theorem begin_bank {r : ℕ} (I : Impl ID.sig) (j : Fin r) (s : State r) (h : Inv I j s) :
    encode (begin j s).2=encode s.2 := by
  apply congrArg List.ofFn
  funext k
  by_cases e : k=j
  · subst k;simp [begin,h.1]
  · simp [begin,Function.update_of_ne e,reset]
theorem unchanged_phase (p : ID.Params) (I : Impl ID.sig) (vk q : W) (op : Bool) (s : ID.GameState)
    (a : W × ID.GameState) (ha : a∈(single p I vk [] (if op then 4 else 5) q s).support) :
    a.2.impersonating=s.impersonating := by
  cases op <;> simp (config:={decide:=true}) only [single,ID.oracle,ite_false,ite_true,Bool.false_eq_true] at ha
  all_goals repeat' first | split at ha | (rw [PMF.mem_support_pure_iff] at ha;subst a;rfl)
  all_goals obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
  all_goals rfl
theorem changed {r : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk q : W) (op : Bool)
    (j k : Fin r) (ne : k≠j) (s : State r) (h : Inv I j s) (a : W × ID.GameState)
    (ha : a∈(single p I vk [] (if op then 4 else 5) q (s.2 k)).support) :
    Inv I j (s.1,Function.update s.2 k a.2) ∧ a.1.length≤IDHonestReply.limit I := by
  obtain ⟨valid,bound⟩ := IDPrivateEvolution.single p I vk q op _ (h.2.1 k) a ha
  refine ⟨⟨by simpa [Function.update_of_ne ne.symm] using h.1,?_,?_⟩,bound⟩
  · intro x;by_cases e : x=k
    · subst x;simpa using valid
    · simpa [Function.update_of_ne e] using h.2.1 x
  · intro x n;by_cases e : x=k
    · subst x;simpa using (unchanged_phase p I vk q op _ a ha).trans (h.2.2 k ne)
    · simpa [Function.update_of_ne e] using h.2.2 x n
end Foundations.IDPrivateHostSpace
