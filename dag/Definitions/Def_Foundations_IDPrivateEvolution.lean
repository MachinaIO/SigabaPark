import Definitions.Def_Foundations_IDPrivateCapacity
/-! # Preservation of private verifier widths
Every local opening samples both outputs from the first verifier. Retiring a
session only erases a saved word, irrespective of the second verifier's verdict. -/
namespace Foundations.IDPrivateEvolution
open SigabaNeo Cslib IDHostCircuit IDPrivateCapacity
def Inv (I : Impl ID.sig) (s : ID.GameState) :=
  IDHonestReply.Inv s ∧ bounded (I.machine ID.Alg.verify1).time s
theorem empty (I : Impl ID.sig) : Inv I {} := by
  simp [Inv,IDHonestReply.Inv,bounded]
theorem beginSlot (I : Impl ID.sig) (s : ID.GameState) (h : Inv I s) : Inv I (IDRepeatedHost.beginSlot s) := h
theorem single (p : ID.Params) (I : Impl ID.sig) (vk msg : W) (op : Bool) (s : ID.GameState)
    (ok : Inv I s) (a : W × ID.GameState)
    (ha : a∈(IDRepeatedHost.single p I vk [] (if op then 4 else 5) msg s).support) :
    Inv I a.2 ∧ a.1.length≤IDHonestReply.limit I := by
  have honest := IDHonestReply.step p I vk [] ((if op then 2 else 3),msg) s ok.1 a
  have m : IDRepeatedHost.ordinary p I vk [] ((if op then 2 else 3),msg) s =
      IDRepeatedHost.single p I vk [] (if op then 4 else 5) msg s := by cases op <;> rfl
  have h := honest (m ▸ ha)
  refine ⟨⟨h.1,?_⟩,h.2⟩
  cases op
  · simp (config:={decide:=true}) only [IDRepeatedHost.single,ID.oracle,ite_false,Bool.false_eq_true] at ha
    repeat' first | split at ha | (rw [PMF.mem_support_pure_iff] at ha;subst a;exact ok.2)
    all_goals obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    all_goals intro v b hm
    all_goals apply ok.2 v b
    all_goals rcases List.mem_or_eq_of_mem_set hm with old|eq
    all_goals first | contradiction | exact old
  · simp (config:={decide:=true}) only [IDRepeatedHost.single,ID.oracle,ite_true,ite_false] at ha
    split at ha
    · obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      intro w b hm
      simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at hm
      rcases hm with old|⟨rfl,_⟩
      · exact ok.2 _ _ old
      · exact (IDPrivateBank.firstWidth p I vk msg v hv).2
    · rw [PMF.mem_support_pure_iff] at ha;subst a;exact ok.2
end Foundations.IDPrivateEvolution
