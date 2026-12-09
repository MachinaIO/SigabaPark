import Definitions.Def_Foundations_IDSlotTransition
import CslibFrontier.Probability.PMF.Support
/-! # Realizing the normalized verifier's storage function and final decision
The first native verifier supplies the stored commitment. Its private challenge
is discarded, and the externally delivered challenge is used for verification. -/
namespace Foundations.IDVerifierDecision
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open IDHostCircuit ShamirRoot MerkleBounds GGMHM GlueP SchnorrID ElGamalM
noncomputable def keeper (M : Machine) :=
  let V := IDNativeOutput.machine M true 1
  V.andThenLin (IDHostPacket.part true V.time).M
private theorem head_run (V : Machine) (x : W) :
    (V.andThenLin (IDHostPacket.part true V.time).M).run x=(V.run x).map unframe := by
  rw [Machine.run_andThenLin,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  exact IDHostPacket.part_run true V.time s (MLoop.length_le_time_of_mem_run V x s hs)
theorem keep_run {p : ID.Params} {I : Impl ID.sig} {h : ℕ} {vk : W} {keep : W → W} {g : W → W → W → Prop}
    (hl : IDDirectBridge.Laws p I h vk keep g) (t : W) :
    (keeper (I.machine ID.Alg.verify1)).run (encodeTuple [ID.paramsWord p,vk,t])=PMF.pure (keep t) := by
  let M := I.machine ID.Alg.verify1
  let V := IDNativeOutput.machine M true 1
  let x := encodeTuple [ID.paramsWord p,vk,t]
  have law : V.run x=(ID.verify1 p I vk t).map Prod.snd := by
    rw [ID.verify1,out2,Impl.run,PMF.map_comp,PMF.map_comp];exact IDNativeOutput.execution M true 1 x
  have eq : (keeper M).run x=(V.run x).map unframe := head_run V x
  rw [eq,law,hl.verify1,PMF.map_comp,PMF.map_comp]
  exact map_eq_pure_of_const _ _ _ (by intro c _;simp [Function.comp_def,vstOf,encodeTuple_cons])
def compare : Prog 42 := putW 1 [true] ⨾ .prim (.eq 0 1 41)
noncomputable def tester (N : ℕ) := pM compare N
theorem tester_run (N : ℕ) (s : W) (h : s.length≤N) :
    (tester N).run s=PMF.pure [decide (s=[true])] := by
  have lf : compare.LoopFree := ⟨loopFree_putW ..,trivial⟩
  have cf : compare.CoinFree := Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,rfl⟩
  rw [tester,run_pM_law _ lf _ _ h,law_eq_run_of_coinFree _ cf,PMF.pure_map,compare,run_seq,run_putW,run_prim]
  simp [Prim.apply,inputStore]
noncomputable def flag (M : Machine) :=
  let V := IDNativeOutput.machine M false 0
  V.andThenLin (tester V.time)
open Classical in
theorem flag_run {p : ID.Params} {I : Impl ID.sig} {h : ℕ} {vk : W} {keep : W → W} {g : W → W → W → Prop}
    (hl : IDDirectBridge.Laws p I h vk keep g) (t c z : W) (width : c.length=h) :
    (flag (I.machine ID.Alg.verify2)).run (encodeTuple [ID.paramsWord p,vk,vstOf (keep t) c,z])=
      PMF.pure (if g t c z then [true] else [false]) := by
  classical
  let M := I.machine ID.Alg.verify2
  let V := IDNativeOutput.machine M false 0
  let x := encodeTuple [ID.paramsWord p,vk,vstOf (keep t) c,z]
  have law : V.run x=ID.verify2 p I vk (vstOf (keep t) c) z := by
    rw [ID.verify2,out1,Impl.run,PMF.map_comp];exact IDNativeOutput.execution M false 0 x
  change (V.andThenLin (tester V.time)).run x=_
  rw [Machine.run_andThenLin]
  apply Probability.PMF.bind_eq_pure_of_forall_mem_support
  intro s hs
  have len := MLoop.length_le_time_of_mem_run V x s hs
  rw [law] at hs
  have hh := hl.verify2 t c z width s hs
  change s=[true] ↔ _ at hh
  rw [tester_run _ _ len]
  by_cases hit : g t c z <;> simp [hh,hit]
theorem keep_cost : ∃ K d : ℕ,∀ M : Machine,(keeper M).cost≤K*(M.cost+1)^d := by
  let V := fun M : Machine => IDNativeOutput.machine M true 1
  have hv : Poly (fun M : Machine => M.cost) (fun M => (V M).cost) := IDNativeOutput.uniform true 1
  have ht := hv.of_le (fun M => Nat.le_add_right (V M).time (V M).descLen)
  have hp : Poly (fun M : Machine => M.cost) (fun M => (IDHostPacket.part true (V M).time).bound) := by
    simp only [IDHostPacket.part,IDHostPacket.partP,ite_true,pcount,pcount_rdN,Prog.nop]
    repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  exact (((const 500000).mul hv).mul (hp.of_le (fun M => (IDHostPacket.part true (V M).time).cost))).of_le
    (fun M => Machine.cost_andThenLin_le_mul ..)
theorem flag_cost : ∃ K d : ℕ,∀ M : Machine,(flag M).cost≤K*(M.cost+1)^d := by
  let V := fun M : Machine => IDNativeOutput.machine M false 0
  have hv : Poly (fun M : Machine => M.cost) (fun M => (V M).cost) := IDNativeOutput.uniform false 0
  have ht := hv.of_le (fun M => Nat.le_add_right (V M).time (V M).descLen)
  have hp := ((const KM).mul (((ht.add (const (pcount compare))).add (const 1)).pow 2)).of_le
    (fun M => cost_pM_le compare (show compare.LoopFree from ⟨loopFree_putW ..,trivial⟩) (V M).time)
  exact (((const 500000).mul hv).mul hp).of_le (fun M => Machine.cost_andThenLin_le_mul (V M) (tester (V M).time))
end Foundations.IDVerifierDecision
