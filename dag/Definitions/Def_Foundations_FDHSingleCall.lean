import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_SaltedReducerCost
import Definitions.Def_Foundations_ThresholdOracleClock

/-! # A ROM call with a saved suffix and a closed continuation
A closed machine emits a hash coordinate and an auxiliary word. The
single external query returns the capped digest. The closed continuation
receives that digest and the saved word in canonical frames. -/
namespace Foundations.FDHSingleCall
open SigabaNeo Cslib ROM
noncomputable def initial (T L W : ℕ) :=
  OutQ.outQuery (ThresholdOracleClock.machine (GGMHM.idM T)) (2*L+2*W+2)
noncomputable def horizon (T L W : ℕ) (post : Machine) :=
  (SaltedSignatureReducer.driver (initial T L W) post).time
noncomputable def machine (T L W : ℕ) (lens : List ℕ) (pre post : Machine) :=
  SaltedSignatureReducer.machine (initial T L W) pre post lens L

theorem law {σ : Type} (T L W : ℕ) (lens : List ℕ) (pre post : Machine)
    (draw : Word → PMF (Word × Word))
    (init : ∀ q,q.length≤horizon T L W post → pre.run q=(draw q).map fun z => encodeTuple [z.1,z.2])
    (tags : ∀ q : Word,q.length∈lens → ∀ z∈(draw q).support,z.2.length≤W)
    (O : Fin 1 × Word → StateT σ PMF Word) (x : Word) (s : σ) (len : x.length≤T) (adm : x.length∈lens) :
    (machine T L W lens pre post).runWith O x s =
      (draw x).bind fun z => (O (0,z.1) s).bind fun a =>
        (post.run (encodeTuple [a.1.take L,z.2])).map (fun w => (w,a.2)) := by
  let J := SaltedForwardMachine.joint O draw lens L
  have cap (w : Word) (u : Unit × σ) (r : Word × Unit × σ) (hr : r∈(J (Fin.last 0,w) u).support) :
      r.1.length≤2*L+2*W+2 := by
    by_cases valid : w.length∈lens
    · simp only [J,SaltedForwardMachine.joint,valid,ite_true,PMF.mem_support_bind_iff] at hr
      obtain ⟨z,hz,hr⟩ := hr
      obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      have := tags w valid z hz
      have := List.length_take_le L a.1
      simp [PRFMAC.length_two];omega
    · simp [J,SaltedForwardMachine.joint,valid] at hr;simp [hr]
  rw [machine,SaltedSignatureReducer.composed O _ _ _ draw lens L init,
    initial,OutQ.runWith_outQuery _ _ J _ _ (ThresholdOracleClock.halts _ _ _ _) cap,
    ThresholdOracleClock.law,LamportR.runWith_closed,GGMHM.run_idM T x len,PMF.pure_map,PMF.pure_bind]
  simp only [J,SaltedForwardMachine.joint,adm,ite_true,PMF.bind_bind,PMF.bind_map]
  rfl
end Foundations.FDHSingleCall
