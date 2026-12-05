import Definitions.Def_Foundations_ROMKDFReduction
import Definitions.Def_Foundations_GlueP_Bounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PrefixLocality

/-! # Preparing the KDF distinguisher input on unbounded leakage
The recorder's input already contains the parameter and leakage frames. Its bounded loader
retains a clock-sized prefix and appends one freshly sampled challenge frame. Prefix
locality of the adversary preserves the full run, including its public query history. -/
namespace Foundations.ROMKDF.InputTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GGMHM GlueP ROM

def prog (m : ℕ) : Prog 42 :=
  coinsL 1 2 m ⨾ .prim (.copy 41 0) ⨾ frmN 41 1 m

theorem lf (m : ℕ) : (prog m).LoopFree := ⟨lf_coinsL ..,trivial,lf_frmN ..⟩

noncomputable def machine (t m : ℕ) := boundedM (prog m) t

def appendChallenge (t : ℕ) (x y : Word) := x.take (t+1) ++ MultiTapeTM.frame y

theorem law_machine (t m : ℕ) (x : Word) :
    (machine t m).run x = (uniformWord m).map (appendChallenge t x) := by
  rw [machine,boundedM,XProg.run_toMachineB (.prog (prog m)) (wf_of_lf _ (lf m))]
  let store := inputStore (0 : Fin 42) (x.take (t+1))
  change (law (prog m) store).map (fun s => s 41) = _
  rw [prog,law_seq,law_coinsL (by decide) _ _ (by simp [store,inputStore]),PMF.bind_map,PMF.map_bind,PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  have hy' := BitString.length_of_mem_support_uniformList hy
  simp only [Function.comp_apply,law_seq,law_prim,PMF.pure_bind,
    law_eq_run_of_coinFree _ (cf_frmN ..),PMF.pure_map]
  rw [run_frmN (by decide) _ _ (by simp [Prim.apply,store,inputStore,hy'])]
  simp [store,inputStore,Prim.apply,appendChallenge]

theorem cost (t m : ℕ) : (machine t m).cost ≤
    (KM+6*3^42*65*241)*(t+8*m+8)^2 := by
  apply (cost_boundedM_le _ (lf m) _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [prog,pcount,pcount_coinsL,pcount_frmN]; omega

theorem locality (A : Machine 1) (x y : Word) :
    A.machine.runOracle A.time (appendChallenge A.time x y) =
    A.machine.runOracle A.time (x++MultiTapeTM.frame y) := by
  by_cases hx : x.length ≤ A.time+1
  · simp [appendChallenge,List.take_of_length_le hx]
  · rw [← A.machine.runOracle_take A.time (appendChallenge A.time x y),
        ← A.machine.runOracle_take A.time (x++MultiTapeTM.frame y)]
    congr 1
    simp [appendChallenge,List.take_append,List.take_take,Nat.min_eq_left,
      Nat.sub_eq_zero_of_le (show A.time ≤ x.length by omega),
      Nat.sub_eq_zero_of_le (show A.time ≤ (x.take (A.time+1)).length by simp; omega)] <;> omega

theorem prepare_log (h : ROM.Params) (A : Machine 1) (leak : Word) :
    ((machine A.time h.outLen).run (encodeTuple [paramsWord h,leak])).bind (fun u =>
      (A.runWith (fun q => ROM.hash h true q.2) u empty).map fun r => r.2.publicLog)
      = simulatedList h A leak := by
  rw [law_machine,PMF.bind_map,simulatedList]
  apply congrArg (PMF.bind _)
  funext y
  unfold Machine.runWith
  simp only [Function.comp_apply,locality]
  rw [show encodeTuple [paramsWord h,leak,y] = encodeTuple [paramsWord h,leak] ++ MultiTapeTM.frame y
    by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]]

end Foundations.ROMKDF.InputTape
