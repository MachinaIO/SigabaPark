import Definitions.Def_Foundations_FourSymbolState
import Definitions.Def_Foundations_NextBitForward
import Definitions.Def_Foundations_FiniteDist

/-! Finite observations for the two four-symbol counterexamples. The input
is four bits encoding the two observed symbols. The tests read exactly the
second symbol or both symbols, respectively. -/
namespace Foundations.FourSymbolTests
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Cslib.Probability.PMF FourSymbolState

def encode (z : Fin 4 × Fin 4) := toBits 2 z.1.val ++ toBits 2 z.2.val
def skip : ℕ → Prog 3
  | 0 => nop 0
  | n+1 => .prim (.tail 0) ⨾ skip n
def code (d : ℕ) (w : List Bool) : Prog 3 := skip d ⨾ putW 1 w ⨾ .prim (.eq 0 1 2)
noncomputable def machine (d : ℕ) (w : List Bool) (L : ℕ) := (code d w).toMachine 0 2 L

theorem run_skip (d : ℕ) (s : Store 3) : run (skip d) s = Function.update s 0 ((s 0).drop d) := by
  induction d generalizing s with
  | zero => simp [skip]
  | succ d ih =>
    simp [skip,run_seq,run_prim,Prim.apply,ih,←List.drop_one,List.drop_drop,Nat.add_comm]

theorem flags (d : ℕ) : (skip d).LoopFree ∧ (skip d).CoinFree ∧ (skip d).pcount=d+1 := by
  induction d with
  | zero => exact ⟨trivial,rfl,rfl⟩
  | succ d ih => exact ⟨⟨trivial,ih.1⟩,by simpa [skip,CoinFree,coinFreeB] using ih.2.1,by simp [skip,pcount,ih.2.2]; omega⟩

theorem law (d : ℕ) (w : List Bool) (L : ℕ) (x : List Bool) (h : x.length≤L) :
    (machine d w L).run x=PMF.pure [decide (x.drop d=w)] := by
  have l : (code d w).LoopFree := ⟨(flags d).1,loopFree_putW ..,trivial⟩
  have c : (code d w).CoinFree := by
    simpa [code,CoinFree,coinFreeB] using And.intro (flags d).2.1 (coinFree_putW (1:Fin 3) w)
  rw [machine,run_toMachine _ (ElGamalM.wf_of_lf _ l) _ _ _ _ h,law_eq_run_of_coinFree _ c,PMF.pure_map]
  simp [code,run_seq,run_skip,run_putW,run_prim,Prim.apply,inputStore]

theorem cost (d : ℕ) (w : List Bool) (L : ℕ) :
    (machine d w L).cost≤NextBitForward.adapterBudget 3 L (d+w.length+3) :=
  NextBitForward.adapter_cost (code d w) ⟨(flags d).1,loopFree_putW ..,trivial⟩ _ _ _ _
    (by simp [code,pcount,(flags d).2.2]; omega)

theorem accept {α : Type} [Fintype α] [Nonempty α] (o : α → Fin 4 × Fin 4) (d : ℕ) (w : List Bool) :
    (machine d w 4).acceptProb ((uniformOfFintype α).map (encode ∘ o)) =
      prob (uniformOfFintype α) (fun x => (encode (o x)).drop d=w) := by
  let test := fun a => [decide ((encode (o a)).drop d=w)]
  have e : ∀ a, (machine d w 4).run ((encode ∘ o) a)=PMF.pure (test a) := fun a =>
    law d w 4 (encode (o a)) (by simp [encode])
  unfold Machine.acceptProb prob
  rw [PMF.bind_map]
  change (((uniformOfFintype α).bind (fun a => (machine d w 4).run ((encode ∘ o) a))) [true]).toReal = _
  simp_rw [e]
  change (((uniformOfFintype α).bind (PMF.pure ∘ test)) [true]).toReal = _
  rw [PMF.bind_pure_comp,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  congr 2
  ext a
  simp [test]

end Foundations.FourSymbolTests
