import Definitions.Def_Foundations_OPRFReceiverNativeCalls
import Definitions.Def_Foundations_CW_Adder

/-! # Private receiver-state tape for §11.6.3
Two independent fair-bit blocks give the nonzero multiplicative blinder and the
additive mask by modular reduction. The first residue is incremented before
use. The setup tape retains both words with the runtime input for all calls. -/
namespace Foundations.OPRFReceiverSetup
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashStages RSAHashWires OPRFRegisterPower GGMHM GlueP ElGamalM

def incP (w : ℕ) : Prog 42 := .prim (.copy 24 0) ⨾ .prim (.snoc 25 true) ⨾ CWA.addP w ⨾ .prim (.copy 41 26)
noncomputable def incr (w : ℕ) := boundedM (incP w) w
theorem inc_run (w j : ℕ) (hj : j<2^w) : (incr w).run (num w j)=PMF.pure (num w (j+1)) := by
  rw [incr,run_boundedM _ (show (incP w).LoopFree from ⟨trivial,trivial,CWA.lf_addP _,trivial⟩)
    (show (incP w).CoinFree from EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl (EtMR.cf_seq2 (CWA.cf_addP _) rfl))) _
    _]
  rw [List.take_of_length_le (show (num w j).length≤w+1 by simp [num])]
  simp only [incP,run_seq,run_prim]
  rw [CWA.run_addP _ _ rfl rfl rfl rfl]
  simp [Prim.apply,inputStore,CarterWegman.addTag,CarterWegman.wordVal_eq_val,num,ModArith.toBits_lt_val hj,val_cons]
noncomputable def blinder (w q bits : ℕ) :=
  (SubsetSumCoinTape.machine w (q-1) bits).andThenLin (incr w)
noncomputable def law (w q bits : ℕ) (x : List Bool) :=
  (BitString.uniformList bits).bind fun a => (BitString.uniformList bits).map fun b =>
    num w (val b%q) ++ (num w (val a%(q-1)+1) ++ x)

noncomputable def init (k w q bits : ℕ) : Stage :=
  seq (routeN k [] (tuple [.input]))
    (seq (save [k] (.literal []) (SigmaParallel.stage (blinder w q bits)))
      (seq (save [w,k] (.literal []) (SigmaParallel.stage (SubsetSumCoinTape.machine w q bits)))
        (route [w,w,k] (.cat (.reg 0) (.cat (.reg 1) (.reg 2))))))

theorem blinder_law (w q bits : ℕ) (hq : 1<q) (room : 2*q≤2^w) :
    (blinder w q bits).run [] =
      (BitString.uniformList bits).map fun a => num w (val a%(q-1)+1) := by
  haveI : NeZero (q-1) := ⟨by omega⟩
  rw [blinder,Machine.run_andThenLin,SubsetSumCoinTape.raw w (q-1) bits (by omega),
    PMF.bind_map,← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext a
  exact inc_run _ _ ((Nat.mod_lt _ (by omega)).trans_le (by omega))

theorem initial (k w q bits : ℕ) (hq : 1<q) (room : 2*q≤2^w) (x : List Bool) (hx : x.length=k) :
    (init k w q bits).M.run x=law w q bits x := by
  haveI : NeZero q := ⟨by omega⟩
  have frame : (routeN k [] (tuple [.input])).M.run x=PMF.pure (encodeTuple [x]) := by
    rw [routeN,routing _ _ _ _ hx];simp [eval]
  rw [init,followed _ _ _ _ frame,ShamirRoot.seq,Machine.run_andThenLin,GQTape.save_law _ _ _ [x] (by simp [hx]),
    PMF.bind_map]
  change ((blinder w q bits).run []).bind _=_
  rw [blinder_law w q bits hq room,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext a
  let r := num w (val a%(q-1)+1)
  change (ShamirRoot.seq _ _).M.run (encodeTuple [r,x])=_
  rw [ShamirRoot.seq,Machine.run_andThenLin,GQTape.save_law _ _ _ [r,x] (by simp [r,num,hx]),PMF.bind_map]
  change ((SubsetSumCoinTape.machine w q bits).run []).bind _=_
  rw [SubsetSumCoinTape.raw w q bits room,PMF.bind_map,← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext b
  simp only [Function.comp_apply]
  rw [route_run [w,w,k] (.cat (.reg 0) (.cat (.reg 1) (.reg 2))) [toBits w (val b%q),r,x] (by simp [r,num,hx])]
  rfl

end Foundations.OPRFReceiverSetup
