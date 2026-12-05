import Definitions.Def_Foundations_FDHNativeCost
import Definitions.Def_Foundations_FDHSharedCost

/-! # Oracle-free simulation of the fixed-key FDH transcript output
For full bounded message admission, the two virtual ports of the compiled
forger can share one internally sampled lazy cache. Closed simulation
preserves the entire output word, including any transcript the adversary
itself exports. Private challenger histories are used in the intermediate
coupling. -/
namespace Foundations.FDHClosedSimulator
open SigabaNeo Cslib ROM
noncomputable def machine (h : ROM.Params) (pw pk : Word) (M : Machine) (A : Machine 2) :=
  FDHSharedCache.machine h (FDHNativeRelay.machine h pw pk M A)

noncomputable def projection (h : ROM.Params) (q : Fin 2 × Word) (t : Table) : PMF (Word × Table) :=
  if q.2.length≤h.maxInput then memoize (fun _ => uniformWord h.outLen) q.2 t else PMF.pure ([],t)

theorem erase (h : ROM.Params) (b : Bool) (q : Fin 2 × Word) (s : State) :
    (ROM.hash h b q.2 s).map (Prod.map id State.table)=projection h q s.table := by
  cases b <;> by_cases len : q.2.length≤h.maxInput <;>
    simp [ROM.hash,record,projection,len,PMF.map_comp,Function.comp_def] <;> exact PMF.map_id _

theorem same (h : ROM.Params) (A : Machine 2) (x : Word) :
    (A.runWith (fun q => ROM.hash h true q.2) x empty).map Prod.fst =
      (A.runWith (FDHNativeRelay.rootHost h (fun _ => true)) x empty).map Prod.fst := by
  have left := ProbOracleComp.runWith_map_state _ (projection h) State.table (erase h true)
    (A.machine.runOracle A.time x) empty
  have right := ProbOracleComp.runWith_map_state (FDHNativeRelay.rootHost h (fun _ => true))
    (projection h) State.table (by
      intro q s
      unfold FDHNativeRelay.rootHost
      split
      · exact erase h true q s
      · by_cases hq : q.2.length≤h.maxInput
        · simp only [hq,decide_true,Bool.and_self,ite_true]
          convert erase h false q s using 2
          funext z; cases z; rfl
        · simp [hq,projection])
    (A.machine.runOracle A.time x) empty
  have e := congrArg (PMF.map Prod.fst) (left.trans right.symm)
  simp only [PMF.map_comp,Function.comp_def,Prod.map_fst,id_eq] at e
  unfold Machine.runWith
  exact e

theorem transcript (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (pk : Word)
    (f inv : Word → Word) (law : ∀ x,x.length≤h.outLen → f x∈(TDF.eval p i pk x).support)
    (pres : Winternitz.LenPres h.outLen f) (inverse : Function.LeftInverse inv f)
    (A : Machine 2) (input : Word) :
    (machine h (TDF.paramsWord p) pk (i.machine TDF.Alg.eval) A).run input =
      (A.runWith (FDHROM.real h (fun _ => true) inv) input empty).map Prod.fst := by
  rw [machine,FDHSharedCache.law,same]
  have e := FDHNativeCost.tdf h p i pk (fun _ => true) f inv law pres inverse A input
  simpa only [PMF.map_comp,Function.comp_def,Prod.map_fst,id_eq] using congrArg (PMF.map Prod.fst) e

theorem uniform : ∃ K d : ℕ,∀ u : FDHNativeCost.Inputs,
    (machine u.h u.pw u.pk u.M u.A).cost≤K*(FDHNativeCost.size u+1)^d := by
  open MerkleBounds in
  change Poly FDHNativeCost.size _
  have m : MerkleBounds.Poly FDHNativeCost.size (fun u => u.h.maxInput) :=
    MerkleBounds.linear (by intro u;unfold FDHNativeCost.size;omega)
  have l : MerkleBounds.Poly FDHNativeCost.size (fun u => u.h.outLen) :=
    MerkleBounds.linear (by intro u;unfold FDHNativeCost.size;omega)
  obtain ⟨K,d,h⟩ := FDHSharedCost.uniform
  apply ((MerkleBounds.const K).mul ((((m.add l).add FDHNativeCost.uniform).add (MerkleBounds.const 1)).pow d)).of_le
  intro u
  exact h (u.h,FDHNativeRelay.machine u.h u.pw u.pk u.M u.A)
end Foundations.FDHClosedSimulator
