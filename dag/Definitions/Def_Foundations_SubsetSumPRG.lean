import Definitions.Def_Foundations_SubsetSumTape
import Definitions.Def_Foundations_NextBitForward

/-! The Foundations PRG interface for public subset-sum weights. The
arithmetic tape has one spare bit and the output encoder emits only the
requested number of low bits. -/
namespace Foundations.SubsetSumPRG
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing

def inputP (p : PRG.Params) : Prog 5 :=
  NumberKit.dropN 0 (ModuloChallenge.prefixLen p) ⨾ DHM.unframeN 1 0 p.seedLen
def inputLen (p : PRG.Params) := ModuloChallenge.prefixLen p+2*p.seedLen+1
noncomputable def readSeed (p : PRG.Params) := (inputP p).toMachine 0 1 (inputLen p)
noncomputable def writeOut (p : PRG.Params) := (DHM.outP 0 p.outLen).toMachine 0 1 (p.outLen+1)
noncomputable def machine (p : PRG.Params) (q : ℕ) (as : List ℕ) :=
  (readSeed p).andThenLin ((SubsetSumTape.generator (p.outLen+1) q as).andThenLin (writeOut p))
theorem inputFlags (p : PRG.Params) : (inputP p).LoopFree ∧ (inputP p).CoinFree := by
  refine ⟨⟨DHM.lf_dropN ..,DHM.lf_unframeN ..⟩,?_⟩
  have h := NumberKit.coinFree_dropN (k := 5) 0 (ModuloChallenge.prefixLen p)
  have g := DHM.cf_unframeN (k := 5) 1 0 p.seedLen
  simp only [inputP,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨h,g⟩
theorem det {k : ℕ} (P : Prog k) (hc : P.CoinFree) (i j : Fin k) (n : ℕ) :
    (P.toMachine i j n).Deterministic :=
  deterministic_ofPTM (((coinIndep_ofDeterministic _).seq (Prog.coinIndep_compile P hc)).seq
    (coinIndep_ofDeterministic _)) _
noncomputable def impl (p : PRG.Params) (q : ℕ) (as : List ℕ) : Impl PRG.sig where
  machine _ := machine p q as
  deterministic _ _ := Carry.deterministic_andThenLin _ _ (det _ (inputFlags p).2 0 1 (inputLen p))
    (Carry.deterministic_andThenLin _ _ (det _ (SubsetSumTape.flags (p.outLen+1) q as).2 0 4 as.length) (det _ (DHM.cf_outP 0 p.outLen) 0 1 (p.outLen+1)))

theorem read_law (p : PRG.Params) (s : List Bool) (hs : s.length=p.seedLen) :
    (readSeed p).run (PRG.challengeWord p s) = PMF.pure s := by
  rw [readSeed,run_toMachine _ (ElGamalM.wf_of_lf _ (inputFlags p).1) _ _ _ _ (by
    simp [PRG.challengeWord,encodeTuple_cons,encodeTuple_nil,inputLen,ModuloChallenge.prefixLen,length_frame,hs]; omega),
    law_eq_run_of_coinFree _ (inputFlags p).2,PMF.pure_map]
  simp only [inputP,run_seq,NumberKit.run_dropN,←hs]
  rw [DHM.run_unframeN (by decide : (1 : Fin 5) ≠ 0) s [] _ (by
    simp [inputStore,PRG.challengeWord,encodeTuple_cons,encodeTuple_nil,ModuloChallenge.prefixLen])]
  simp [inputStore]

theorem write_law (p : PRG.Params) (v : ℕ) :
    (writeOut p).run (toBits (p.outLen+1) v) = PMF.pure (encodeTuple [toBits p.outLen v]) := by
  rw [writeOut,run_toMachine _ (DHM.wf_outP ..) _ _ _ _ (by simp),law_eq_run_of_coinFree _ (DHM.cf_outP ..),PMF.pure_map]
  rw [DHM.run_outP (by decide)]
  · simp [inputStore,ModArith.take_toBits,encodeTuple_cons,encodeTuple_nil]
  · simp [inputStore]

theorem law (p : PRG.Params) {q : ℕ} [NeZero q] (hq : q≤2^p.outLen) (a : Fin p.seedLen → ZMod q)
    (s : Fin p.seedLen → Bool) :
    PRG.gen p (impl p q (List.ofFn (fun i => (a i).val))) (List.ofFn s) =
      PMF.pure (toBits p.outLen (BitString.SubsetSum.hash a s).val) := by
  rw [PRG.gen,Glue.out1_eq_map _ _ (by decide)]
  change ((machine p q _).run (PRG.challengeWord p (List.ofFn s))).map _ = _
  rw [machine,Machine.run_andThenLin,read_law _ _ (by simp),PMF.pure_bind,Machine.run_andThenLin,
    SubsetSumTape.law (by rw [pow_succ]; omega) a s,PMF.pure_bind,write_law,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]

theorem wellFormed (p : PRG.Params) {q : ℕ} [NeZero q] (hq : q≤2^p.outLen) (a : Fin p.seedLen → ZMod q) :
    PRG.WellFormed p (impl p q (List.ofFn (fun i => (a i).val))) := by
  intro s hs v hv
  let seed : Fin p.seedLen → Bool := fun i => s[i.val]'(by omega)
  have e : List.ofFn seed=s := by apply List.ext_getElem <;> simp [seed,hs]
  rw [←e,law _ hq a seed,PMF.support_pure,Set.mem_singleton_iff] at hv
  simp [hv]

def budget (p : PRG.Params) :=
  let a := NextBitForward.adapterBudget 5 (inputLen p) (ModuloChallenge.prefixLen p+3*p.seedLen+2)
  let b := SubsetSumTape.budget (p.outLen+1) p.seedLen
  let c := NextBitForward.adapterBudget 34 (p.outLen+1) (3*p.outLen+3)
  500000*a*(500000*b*c)

theorem cost (p : PRG.Params) (q : ℕ) (as : List ℕ) (hs : as.length=p.seedLen) :
    PRG.cost (impl p q as) ≤ budget p := by
  have hi := NextBitForward.adapter_cost _ (inputFlags p).1 0 1 (inputLen p) (ModuloChallenge.prefixLen p+3*p.seedLen+2)
    (by simp [inputP,pcount,DHM.pcount_dropN,DHM.pcount_unframeN]; omega)
  have ho := NextBitForward.adapter_cost _ (DHM.lf_outP 0 p.outLen) 0 1 (p.outLen+1) _ (DHM.pcount_outP ..).le
  have hb := SubsetSumTape.cost (p.outLen+1) q as
  rw [hs] at hb
  change (machine p q as).cost ≤ _
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hi)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) ho

end Foundations.SubsetSumPRG
