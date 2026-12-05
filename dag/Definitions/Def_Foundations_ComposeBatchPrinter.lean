import Definitions.Def_Foundations_ComposePairPrinter

/-! # Multi-query UHF adversary for hash-then-PRF
Boneh–Shoup Theorem 7.7, equation (7.20), p. 262. Each candidate
is an explicit tape program printing one duplicate-free message batch.
Its clock and description depend on the tuple length. -/
namespace Foundations.ComposeBatchPrinter
open SigabaNeo SigabaNeo.Tape Cslib NumberKit HashComposeMachineView HashComposeMachineSwitch
open ComposePairPrinter (Key family)
noncomputable def printer (p : UHF.Params) (w : List Bool) : Machine :=
  progMachine (emitW (1 : Fin 2) w) (UHF.paramsWord p).length (w.length+1)
def budget (p : UHF.Params) (b : ℕ) : ℕ :=
  let s := 60*b+40
  progClock (UHF.paramsWord p).length (b+1) + 54*s*Machine.entryBits 2 s 0
theorem cost (p : UHF.Params) (w : List Bool) {b : ℕ} (hw : w.length≤b) :
    (printer p w).cost ≤ budget p b := by
  unfold printer budget
  rw [cost_progMachine,size_emitW]
  simp only [Nat.reducePow,Nat.mul_one]
  have hs : 60*w.length+36+4 ≤ 60*b+40 := by omega
  have hd := Nat.size_le_size hs
  unfold progClock primTime Machine.entryBits
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.size_zero,Nat.add_zero] at *
  nlinarith only [hw,hs,hd,Nat.mul_self_le_mul_self hw,Nat.mul_le_mul hs hd,
    Nat.mul_le_mul_right (UHF.paramsWord p).length hw]
noncomputable def packet {M : Type} (m : M ↪ List Bool) (S : Finset M) :=
  encodeTuple (S.toList.map m)
noncomputable def rate {M : Type} (p : UHF.Params) (I : Impl UHF.sig)
    (m : M ↪ List Bool) (S : Finset M) := prob (UHF.muhfExp p I (printer p (packet m S))) (·=true)
theorem packet_len {M : Type} (p : UHF.Params) (m : M ↪ List Bool)
    (valid : ∀ a,UHF.IsMsg p.msgLens (m a)) (S : Finset M) :
    (packet m S).length ≤ S.card*(2*p.msgLens.sup id+1) := by
  apply (Glue.length_encodeTuple_le _ (p.msgLens.sup id) ?_).trans
  · simp
  · intro u hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact Finset.le_sup (f:=id) (valid a)
theorem collision {M : Type} (p : UHF.Params) (I : Impl UHF.sig)
    (m : M ↪ List Bool) (valid : ∀ a,UHF.IsMsg p.msgLens (m a)) (S : Finset M) :
    prob (Probability.PMF.uniformOfFintype (Key p)) (fun k => ¬Set.InjOn (family p I m k) (S : Set M))
      = rate p I m S := by
  classical
  let ms := S.toList.map m
  have dh : UHF.decodeList (encodeTuple ms)=some ms := by
    have h : ∃ xs,encodeTuple xs=encodeTuple ms := ⟨_,rfl⟩
    unfold UHF.decodeList
    rw [dif_pos h,encodeTuple_injective (Classical.choose_spec h)]
  have hv : (∀ u ∈ ms,UHF.IsMsg p.msgLens u) ∧ ms.Nodup := by
    refine ⟨?_,(List.nodup_map_iff m.injective).mpr S.nodup_toList⟩
    intro u hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact valid a
  have run : (printer p (packet m S)).run (UHF.paramsWord p) = PMF.pure (encodeTuple ms) := by
    rw [printer,run_progMachine _ (wf_emitW ..) (coinFree_emitW ..) (pb_emitW _ _) _ le_rfl,run_emitW]
    simp [inputStore,packet,ms]
  have pureList (k : List Bool) (xs : List (List Bool)) :
      xs.mapM (fun u => PMF.pure (HashPairBudget.value p I k u)) =
      PMF.pure (xs.map (HashPairBudget.value p I k)) := by
    induction xs with
    | nil => rfl
    | cons u xs ih => simp [List.mapM_cons,ih,Cslib.Probability.PMF.monad_bind_eq_bind]
  unfold rate UHF.muhfExp
  simp only [run,PMF.pure_bind,UHF.muhfWins,dh,if_pos hv,HashPairBudget.hash_eq,pureList,
    PMF.pure_map,PMF.bind_pure_comp]
  unfold prob
  change _ = ((((Probability.PMF.uniformOfFintype (Key p)).map PRF.funWord).map _).toOuterMeasure _).toReal
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  congr 2
  ext k
  simp only [Set.mem_setOf_eq,Set.mem_preimage,decide_eq_true_eq,ms,List.map_map,
    List.nodup_map_iff_inj_on S.nodup_toList]
  simp [Set.InjOn,family,HashComposeUHF.digest,Function.comp_def]

end Foundations.ComposeBatchPrinter
