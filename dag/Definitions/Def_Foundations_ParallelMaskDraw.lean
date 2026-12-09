import Definitions.Def_Foundations_BonehBoyenScalarMachine
import Definitions.Def_Foundations_ParallelAdaptiveExecution

/-! The PMAC session mask is sampled once on a clocked tape machine. -/
namespace Foundations.ParallelMaskDraw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open BonehBoyen.Sampler (machine shape width setup costBound cost)
open HashComposeMachineView (W)

theorem draw (p t n : ℕ) (hq : 1<p) (x : W) (hx : x.length≤n) :
    (machine p t n).run x=(NumberKit.expSampler p t).map
      (fun a => encodeTuple [toBits (width p) a]) := by
  rw [machine,DHM.run_mach (shape p t) _ hx,← DHM.DHImpl.map_coins t]
  congr 1
  funext u
  let w := width p
  let m := toBits (w+1) p
  let one := toBits (w+1) 1
  let s := Function.update (Function.update (Function.update (inputStore (0 : Fin 34) x) 2 u) 3 m) 4 one
  have hw : p < 2^w := Nat.lt_log2_self
  have hm : 2*p ≤ 2^(w+1) := by rw [pow_succ]; omega
  have em : val m = p := ModArith.toBits_lt_val (by rw [pow_succ]; omega)
  have eo : val one = 1 := ModArith.toBits_lt_val (by rw [pow_succ]; omega)
  have hb : DHM.Blank11 s := (((DHM.DHImpl.blank_input x).update (by decide) u).update (by decide) m).update
    (by decide) one
  have prep : Prog.run (setup p) (Function.update (inputStore (0 : Fin 34) x) 2 u) = s := by
    simp [setup,run_seq,run_putW,s,w,m,one]
  have rr := DHM.run_red s hb (by simp [s,one,m])
    (by intro he; have h := congrArg List.length he; simp [s,m] at h)
    (by simpa [s,em,eo] using hq) (by simpa [s,em,m,length_toBits] using hm)
  rw [prep,ModuloChallenge.core,rr]
  have er : ModArith.mulModW (s 3) (s 4) (s 2) = toBits (w+1) (val u % p) := by
    simp [ModArith.mulModW,s,em,eo,m,length_toBits]
  rw [er,DHM.run_outP (by decide) _ _ (by simp [w])]
  simp [s,inputStore,DHM.bitsLE_eq_toBits,encodeTuple_cons,encodeTuple_nil,w]
  rw [ModArith.take_toBits _ _ _ (by omega)]

noncomputable def resume {p : ℕ} (K : ZMod p → PMF Bool) (packet : W) : PMF Bool :=
  K ((val (StreamCipher.dec1 packet) : ℕ) : ZMod p)

theorem law {p : ℕ} [Fact p.Prime] (t n : ℕ) (x : W) (hx : x.length≤n) (K : ZMod p → PMF Bool) :
    (machine p t n).cost≤costBound p t n ∧
    ((machine p t n).run x).bind (resume K)=ParallelSessionMask.sample t K := by
  refine ⟨cost ..,?_⟩
  have hq : 1<p := (Fact.out : p.Prime).one_lt
  rw [draw p t n hq x hx,←DHM.DHImpl.map_coins t p,PMF.bind_map]
  apply congrArg (PMF.bind (uniformWord t))
  funext u
  have h : val u % p < 2^(width p) := (Nat.mod_lt _ (by omega)).trans Nat.lt_log2_self
  simp [resume,PRFMAC.dec1_encodeTuple_single,ModArith.toBits_lt_val h,Function.comp_def]

end Foundations.ParallelMaskDraw
