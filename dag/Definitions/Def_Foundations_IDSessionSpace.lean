import Definitions.Def_Foundations_IDResumeExecution
/-! # Reachable saved-state sizes of the four-channel interpreter
One slot can open only once. A reused slot therefore cannot grow the
chronological log, even if the adversary continues to send requests. -/
namespace Foundations.IDSessionSpace
open SigabaNeo Cslib IDHostCircuit IDNormalSlot IDResumeRegisters SigabaNeo.Tape SigabaNeo.Tape.Prog Turing.MultiTapeTM
def small {h : ℕ} (T : ℕ) : Slot h → Prop
  | .unused => True
  | .pending t _ => t.length≤T
  | .closed t _ z => t.length≤T ∧ ∀ w∈z,w.length≤T
structure Inv {r h : ℕ} (T U : ℕ) (s : IDSessionResume.State r h) : Prop where
  rows : ∀ j,small T (s.1.1.2 j)
  hist : ∀ a∈s.2,a.1.length≤T
  count : s.2.length+(IDFreshBudget.free s.1.1.2).card≤r
  supply : (encodeTuple s.1.2).length≤U
theorem fresh (r h T U : ℕ) (ts : List W) (hu : (encodeTuple ts).length≤U) :
    Inv T U (IDSessionResume.initial r h ts) :=
  ⟨fun _ => trivial,by simp [IDSessionResume.initial],by simp [IDSessionResume.initial,IDNormalHost.empty,IDFreshBudget.free,IDFreshBudget.unused],hu⟩
private theorem update {h r : ℕ} (ss : Fin r → Slot h) (j : Fin r) (v : Slot h) (hv : IDFreshBudget.unused v=false) :
    IDFreshBudget.free (Function.update ss j v)=(IDFreshBudget.free ss).erase j := by
  ext k;by_cases e : k=j <;> simp [IDFreshBudget.free,Function.update_apply,e,hv]
private theorem finishSmall {h : ℕ} (g : W → W → W → Prop) (T : ℕ) (s : Slot h) (m : W)
    (old : small T s) (hm : m.length≤T) :
    small T (finish g s m).2 ∧ IDFreshBudget.unused (finish g s m).2=IDFreshBudget.unused s := by
  cases s with
  | unused => exact ⟨trivial,rfl⟩
  | closed => exact ⟨old,rfl⟩
  | pending t c =>
    cases e : SchnorrID.finZ m with
    | none => simpa [finish,e] using old
    | some z =>
      have word : m=encodeTuple [[],z] := by simpa [encodeTuple_cons,encodeTuple_nil,frame] using (SchnorrID.SimN.finZ_eq_some_iff m z).mp e
      have len := (Cascade.PacketRoute.field_len [[],z] z (by simp)).trans (word ▸ hm)
      by_cases b : g t (List.ofFn c) z <;> simp [finish,e,b,small,IDFreshBudget.unused] at old ⊢ <;> simp_all
theorem next {r h : ℕ} (T U : ℕ) (g : W → W → W → Prop) (ch : Fin 4) (q : W) (s : IDSessionResume.State r h)
    (c : IDNamedFork.C h) (inv : Inv T U s) (hq : q.length≤T) :
    Inv T U (IDSessionResume.next g ch q s c).2 := by
  obtain ⟨⟨⟨b,ss⟩,ts⟩,log⟩ := s
  obtain ⟨rows,hist,count,supply⟩ := inv
  change (encodeTuple ts).length≤U at supply
  have tail : (encodeTuple ts.tail).length≤U := by rw [←tailStream]; exact (HashSignS.length_dropFrame_le _).trans supply
  have quiet (b' : Bool) : Inv T U (((b',ss),ts.tail),log) := ⟨rows,hist,count,tail⟩
  unfold IDSessionResume.next
  dsimp only
  split
  · apply quiet
  split
  · apply quiet
  split
  · cases e : IDRepeatedHost.readSlot (r:=r) q with
    | none => apply quiet
    | some pair =>
      obtain ⟨j,m⟩ := pair
      have canon := (IDMarkedDispatch.read_iff ..).mp e
      have hm := (Cascade.PacketRoute.field_len [unary j,m] m (by simp)).trans (canon ▸ hq)
      dsimp only
      split
      · cases st : ss j with
        | unused =>
          have mem : j∈IDFreshBudget.free ss := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [st];rfl⟩
          refine ⟨?_,?_,?_,tail⟩
          · intro k;by_cases eq : k=j
            · subst k;simpa [openReply,small] using hm
            · simpa [Function.update_of_ne eq] using rows k
          · simpa [List.mem_append] using (show ∀ a∈log++[(m,c)],a.1.length≤T by
                intro a ha;rcases List.mem_append.mp ha with h|h
                · exact hist a h
                · simpa [List.mem_singleton.mp h] using hm)
          · change (log++[(m,c)]).length+(IDFreshBudget.free (Function.update ss j (.pending m c))).card≤r
            have card := Finset.card_erase_add_one mem
            rw [update _ _ _ rfl,List.length_append];change log.length+(IDFreshBudget.free ss).card≤r at count
            simp only [List.length_singleton];omega
        | pending | closed => apply quiet
      · have f := finishSmall g T (ss j) m (rows j) hm
        have eq : IDFreshBudget.free (Function.update ss j (finish g (ss j) m).2)=IDFreshBudget.free ss := by
          ext k;by_cases z : k=j <;> simp [IDFreshBudget.free,Function.update_apply,z,f.2]
        refine ⟨?_,hist,?_,tail⟩
        · intro k;by_cases z : k=j <;> simp [Function.update_apply,z,rows,f.1]
        · change log.length+_≤r;rw [eq];exact count
  · apply quiet
end Foundations.IDSessionSpace
