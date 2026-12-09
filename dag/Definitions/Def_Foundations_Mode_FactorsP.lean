import Definitions.Def_Foundations_CBC_RedFinal
import Definitions.Def_Foundations_CTR_RedFinal
import Definitions.Def_Foundations_EtM_FactorsP

/-! # Polynomial size and runtime for the CBC and CTR forwarding handlers
Unrolling public rounds adds one copy of the round's state space per block.
Bounds on the variable-size tape programs also account for parser length tests
and the random-IV generation loop.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Foundations.ModeFactors
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Inline Cslib Turing MRoutine
open EtMR EtMM ElGamalM ElGamalM.ElG MerkleBounds CWR.Tape

structure Param where
  p : Cipher.Params
  b : Bool
  n : ℕ
  m : ℕ
  count : ℕ

def z (i : Param) := (Cipher.paramsWord i.p).length+i.n+i.m+i.count

theorem wordB : Poly z (fun i => (Cipher.paramsWord i.p).length) := linear fun i => by unfold z; omega
theorem nB : Poly z Param.n := linear fun i => by unfold z; omega
theorem mB : Poly z Param.m := linear fun i => by unfold z; omega
theorem blocksB : Poly z Param.count := linear fun i => by unfold z; omega
theorem lensB : Poly z (fun i => (encFinset i.p.msgLens).length) := wordB.of_le fun i => by
  change _ ≤ (EtMM.pwE i.p).length; rw [EtMM.len_pwE]; omega
theorem maxB : Poly z (fun i => maxL i.p.msgLens) := lensB.of_le fun _ => Finset.sup_le fun _ h => le_length_encFinset h
theorem testsB : Poly z (fun i => ((lsE i.p).map (·+11)).sum) := ((const 11).mul lensB).of_le fun i => by
  have h := HashSignU.sum_msgLens_le (⟨0,i.p.msgLens,0⟩ : CRHash.Params)
  exact (((Finset.sort_perm_toList i.p.msgLens (· ≤ ·)).map (·+11)).sum_eq).le.trans h
theorem lqB : Poly z (fun i => Lq i.p.msgLens) := ((const 4).mul maxB).add (const 2)
theorem lrB : Poly z (fun i => CTRR.LR i.p i.n) := (((const 2).mul nB).add ((const 2).mul maxB)).add (const 2)

theorem revPC {k : ℕ} (o x : Fin k) : ∀ n, (CTRR.revN o x n).pcount = 2*n+1
  | 0 => by rfl
  | n+1 => by simp [CTRR.revN,pcount,revPC]; omega

theorem card_rep (S S0 : Type) [Finite S] [Finite S0] : ∀ k, Nat.card (CTRR.RepS S S0 k)=k*Nat.card S+Nat.card S0
  | 0 => by simp [CTRR.RepS]
  | k+1 => by rw [CTRR.RepS,Nat.card_sum,card_rep]; ring

def Phase (P : Param → Prog 42) := ∀ B : Param → ℕ, Poly z B →
  ∃ f : Param → ℕ, Poly z f ∧ ∀ i, CWR.Tape.Fits (P i) (B i) (f i)

theorem lfPhase {P : Param → Prog 42} (hl : ∀ i, (P i).LoopFree) (hc : Poly z (fun i => (P i).pcount)) : Phase P := by
  intro B hb
  refine ⟨_,((const 60).mul ((hb.add hc).add (const 1))).mul (((const 2).mul (hb.add hc)).add (const 5)),?_⟩
  exact fun i => fit_lf (hl i) le_rfl (B i)

theorem seqPhase {P Q : Param → Prog 42} (hp : Phase P) (hq : Phase Q) : Phase (fun i => P i ⨾ Q i) := by
  intro B hb; obtain ⟨f,hf,H⟩ := hp B hb; obtain ⟨g,hg,G⟩ := hq f hf
  exact ⟨_,hf.add hg,fun i => fit_seq (H i) (G i)⟩
theorem coinPhase : Phase (fun _ => coinsAt 3 4 5 6) :=
  fun B hb => ⟨_,(const 1000).mul ((hb.add (const 1)).pow 2),fun i => fit_coins (B i)⟩

theorem measure {P : Param → Prog 42} {B : Param → ℕ} (hp : Phase P) (hb : Poly z B) :
    Poly z (fun i => (P i).size) ∧ Poly z (fun i => (P i).timeBoundT (fun _ => B i)) := by
  obtain ⟨f,hf,H⟩ := hp B hb
  exact ⟨hf.of_le (fun i => (H i).1),hf.of_le (fun i => fits_time (H i) (fun _ => le_rfl))⟩
theorem sizeB {f : Param → ℕ} (hf : Poly z f) : Poly z (fun i => (f i).size) :=
  hf.of_le (fun i => MLoop.size_le_self (f i))

namespace Counter
theorem ncB : Poly z (fun i => CTRR.Nc i.p i.n i.m) := ((lqB.add nB).add mB).add (const 3)
theorem nfB : Poly z (fun i => CTRR.Nf i.p i.n i.m) := ((const 4).mul ncB).add (const 8)
theorem phaseA : Phase (fun i => EtMR.stA (CTRR.Nc i.p i.n i.m) (Lq i.p.msgLens) 0 (lsE i.p)) := by
  apply lfPhase (fun i => EtMR.lf_stA ..)
  apply (((((((const 44).mul ncB).add lqB).add (const 0)).add testsB).add (const 140))).of_le
  exact fun _ => EtMR.pcount_stA ..
theorem init1 : Phase (fun i => CTRR.stB1 i.b i.n (CTRR.Nc i.p i.n i.m)) := by
  apply lfPhase (fun i => CTRR.lf_stB1 ..)
  simp only [CTRR.stB1,pcount,pcount_rdN,pcount_pairP,DHM.pcount_emitW,List.length_replicate]
  repeat' first | with_reducible apply const | with_reducible exact nB | with_reducible exact ncB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem init2 : Phase (fun i => CTRR.stB2 i.n) := by
  apply lfPhase (fun i => CTRR.lf_stB2 _)
  simp only [CTRR.stB2,CTRR.oneW,pcount,revPC,DHM.pcount_emitW,List.length_append,List.length_replicate,List.length_singleton]
  have h := nB.of_le (fun i => Nat.sub_le i.n 1)
  repeat' first | with_reducible apply const | with_reducible exact nB | with_reducible exact h | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem phaseInit : Phase (fun i => CTRR.stB i.b i.n (CTRR.Nc i.p i.n i.m)) := seqPhase init1 (seqPhase coinPhase init2)
theorem phasePrep : Phase (fun i => CTRR.prepP i.n i.m (CTRR.Nc i.p i.n i.m)) := by
  apply lfPhase (fun i => CTRR.lf_prepP ..)
  simp only [CTRR.prepP,pcount,pcount_nop42,revPC,pcount_frmN,DHM.pcount_emitW,List.length_replicate,ElG.pcount_moveN,DHM.pcount_dropN]
  repeat' first | with_reducible apply const | with_reducible exact nB | with_reducible exact mB | with_reducible exact ncB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem phasePost : Phase (fun i => CTRR.postP i.m) := by
  apply lfPhase (fun i => CTRR.lf_postP ..)
  simp only [CTRR.postP,pcount,pcount_nop42,revPC,pcount_frmN,DHM.pcount_emitW,List.length_replicate,ElG.pcount_moveN,DHM.pcount_dropN]
  repeat' first | with_reducible apply const | with_reducible exact nB | with_reducible exact mB | with_reducible exact ncB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem phaseEnd : Phase (fun i => CTRR.finP (CTRR.Nc i.p i.n i.m)) := by
  apply lfPhase (fun i => CTRR.lf_finP _)
  simp only [CTRR.finP,pcount,pcount_nop42,revPC,pcount_frmN,DHM.pcount_emitW,List.length_replicate,ElG.pcount_moveN,DHM.pcount_dropN]
  repeat' first | with_reducible apply const | with_reducible exact nB | with_reducible exact mB | with_reducible exact ncB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem phaseNop : Phase (fun i => (Prog.nop (2 : Fin 42))) := by
  apply lfPhase (fun i => lf_nop' _)
  exact const _
theorem bothA : Poly z (fun i => (EtMR.stA (CTRR.Nc i.p i.n i.m) (Lq i.p.msgLens) 0 (lsE i.p)).size) ∧ Poly z (fun i => (EtMR.stA (CTRR.Nc i.p i.n i.m) (Lq i.p.msgLens) 0 (lsE i.p)).timeBoundT (CTRR.ℓg i.p i.n i.m)) := measure phaseA nfB
theorem bothInit : Poly z (fun i => (CTRR.stB i.b i.n (CTRR.Nc i.p i.n i.m)).size) ∧ Poly z (fun i => (CTRR.stB i.b i.n (CTRR.Nc i.p i.n i.m)).timeBoundT (CTRR.ℓg i.p i.n i.m)) := measure phaseInit nfB
theorem bothPrep : Poly z (fun i => (CTRR.prepP i.n i.m (CTRR.Nc i.p i.n i.m)).size) ∧ Poly z (fun i => (CTRR.prepP i.n i.m (CTRR.Nc i.p i.n i.m)).timeBoundT (CTRR.ℓg i.p i.n i.m)) := measure phasePrep nfB
theorem bothPost : Poly z (fun i => (CTRR.postP i.m).size) ∧ Poly z (fun i => (CTRR.postP i.m).timeBoundT (CTRR.ℓg i.p i.n i.m)) := measure phasePost nfB
theorem bothEnd : Poly z (fun i => (CTRR.finP (CTRR.Nc i.p i.n i.m)).size) ∧ Poly z (fun i => (CTRR.finP (CTRR.Nc i.p i.n i.m)).timeBoundT (CTRR.ℓg i.p i.n i.m)) := measure phaseEnd nfB
theorem bothNop : Poly z (fun i => ((Prog.nop (2 : Fin 42))).size) ∧ Poly z (fun i => ((Prog.nop (2 : Fin 42))).timeBoundT (CTRR.ℓg i.p i.n i.m)) := measure phaseNop nfB
theorem clockB : Poly z (fun i => CTRR.tMain i.p i.b i.n i.m i.count) := by
  unfold CTRR.tMain CTRR.tY CTRR.tR CTRR.tP CTRR.tQP CTRR.tB CTRR.tF CTRR.tN takeTime queryTime
  repeat' first | with_reducible apply const | with_reducible exact bothA.2 | with_reducible exact bothInit.2 | with_reducible exact bothPrep.2 | with_reducible exact bothPost.2 | with_reducible exact bothEnd.2 | with_reducible exact bothNop.2 | with_reducible exact blocksB | with_reducible exact nB | with_reducible exact mB | with_reducible exact lqB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem cardB : Poly z (fun i => Fintype.card (CTRR.HfR i.p i.b i.n i.m i.count 0).State) := by
  unfold CTRR.HfR
  simp only [states_fwdF,Nat.card_sum,natCard_option',natCard_prog,natCard_QTS,card_rep,Nat.card_prod,Nat.card_fin]
  repeat' first | with_reducible apply const | with_reducible exact bothA.1 | with_reducible exact bothInit.1 | with_reducible exact bothPrep.1 | with_reducible exact bothPost.1 | with_reducible exact bothEnd.1 | with_reducible exact bothNop.1 | with_reducible exact blocksB | with_reducible exact lqB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem factor : Poly z (fun i => CTRR.RB i.p i.b i.n i.m i.count) := by
  have he (i : Param) : (InlineFwd.H₀ (CTRR.HfR i.p i.b i.n i.m i.count) 0).states = Fintype.card (CTRR.HfR i.p i.b i.n i.m i.count 0).State + 1 := Fintype.card_option
  unfold CTRR.RB InlineFwd.fwdFactor0 linFactor linDescFactor fixFactor
  simp only [Fin.sum_univ_one,he]
  repeat' first | with_reducible apply const | with_reducible exact wordB | with_reducible exact lrB | with_reducible exact clockB | with_reducible exact cardB | with_reducible apply sizeB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
end Counter
namespace Chain
theorem ncB : Poly z (fun i => CTRR.Nc i.p i.n i.n) := ((lqB.add nB).add nB).add (const 3)
theorem nfB : Poly z (fun i => CTRR.Nf i.p i.n i.n) := ((const 4).mul ncB).add (const 8)
theorem phaseA : Phase (fun i => EtMR.stA (CTRR.Nc i.p i.n i.n) (Lq i.p.msgLens) 0 (lsE i.p)) := by
  apply lfPhase (fun i => EtMR.lf_stA ..)
  apply (((((((const 44).mul ncB).add lqB).add (const 0)).add testsB).add (const 140))).of_le
  exact fun _ => EtMR.pcount_stA ..
theorem init1 : Phase (fun i => CTRR.stB1 i.b i.n (CTRR.Nc i.p i.n i.n)) := by
  apply lfPhase (fun i => CTRR.lf_stB1 ..)
  simp only [CTRR.stB1,pcount,pcount_rdN,pcount_pairP,DHM.pcount_emitW,List.length_replicate]
  repeat' first | with_reducible apply const | with_reducible exact nB | with_reducible exact ncB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem init2 : Phase (fun _ => CBCR.stB2) := lfPhase (fun _ => CBCR.lf_stB2) (const _)
theorem phaseInit : Phase (fun i => CBCR.stB i.b i.n (CTRR.Nc i.p i.n i.n)) := seqPhase init1 (seqPhase coinPhase init2)
theorem phasePrep : Phase (fun i => CBCR.prepP i.n (CTRR.Nc i.p i.n i.n)) := by
  apply lfPhase (fun i => CBCR.lf_prepP ..)
  simp only [CBCR.prepP,pcount,pcount_nop42,revPC,pcount_frmN,DHM.pcount_emitW,List.length_replicate,ElG.pcount_moveN,DHM.pcount_dropN]
  repeat' first | with_reducible apply const | with_reducible exact nB | with_reducible exact mB | with_reducible exact ncB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem phasePost : Phase (fun i => CBCR.postP i.n) := by
  apply lfPhase (fun i => CBCR.lf_postP ..)
  simp only [CBCR.postP,pcount,pcount_nop42,revPC,pcount_frmN,DHM.pcount_emitW,List.length_replicate,ElG.pcount_moveN,DHM.pcount_dropN]
  repeat' first | with_reducible apply const | with_reducible exact nB | with_reducible exact mB | with_reducible exact ncB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem phaseEnd : Phase (fun i => CBCR.finP) := by
  apply lfPhase (fun i => CBCR.lf_finP)
  exact const _
theorem phaseNop : Phase (fun i => (Prog.nop (2 : Fin 42))) := by
  apply lfPhase (fun i => lf_nop' _)
  exact const _
theorem bothA : Poly z (fun i => (EtMR.stA (CTRR.Nc i.p i.n i.n) (Lq i.p.msgLens) 0 (lsE i.p)).size) ∧ Poly z (fun i => (EtMR.stA (CTRR.Nc i.p i.n i.n) (Lq i.p.msgLens) 0 (lsE i.p)).timeBoundT (CTRR.ℓg i.p i.n i.n)) := measure phaseA nfB
theorem bothInit : Poly z (fun i => (CBCR.stB i.b i.n (CTRR.Nc i.p i.n i.n)).size) ∧ Poly z (fun i => (CBCR.stB i.b i.n (CTRR.Nc i.p i.n i.n)).timeBoundT (CTRR.ℓg i.p i.n i.n)) := measure phaseInit nfB
theorem bothPrep : Poly z (fun i => (CBCR.prepP i.n (CTRR.Nc i.p i.n i.n)).size) ∧ Poly z (fun i => (CBCR.prepP i.n (CTRR.Nc i.p i.n i.n)).timeBoundT (CTRR.ℓg i.p i.n i.n)) := measure phasePrep nfB
theorem bothPost : Poly z (fun i => (CBCR.postP i.n).size) ∧ Poly z (fun i => (CBCR.postP i.n).timeBoundT (CTRR.ℓg i.p i.n i.n)) := measure phasePost nfB
theorem bothEnd : Poly z (fun i => (CBCR.finP).size) ∧ Poly z (fun i => (CBCR.finP).timeBoundT (CTRR.ℓg i.p i.n i.n)) := measure phaseEnd nfB
theorem bothNop : Poly z (fun i => ((Prog.nop (2 : Fin 42))).size) ∧ Poly z (fun i => ((Prog.nop (2 : Fin 42))).timeBoundT (CTRR.ℓg i.p i.n i.n)) := measure phaseNop nfB
theorem clockB : Poly z (fun i => CBCR.tMain i.p i.b i.n i.count) := by
  unfold CBCR.tMain CBCR.tY CBCR.tR CBCR.tP CBCR.tQP CBCR.tB CBCR.tF CTRR.tN takeTime queryTime
  repeat' first | with_reducible apply const | with_reducible exact bothA.2 | with_reducible exact bothInit.2 | with_reducible exact bothPrep.2 | with_reducible exact bothPost.2 | with_reducible exact bothEnd.2 | with_reducible exact bothNop.2 | with_reducible exact blocksB | with_reducible exact nB | with_reducible exact mB | with_reducible exact lqB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem cardB : Poly z (fun i => Fintype.card (CBCR.HfR i.p i.b i.n i.count 0).State) := by
  unfold CBCR.HfR
  simp only [states_fwdF,Nat.card_sum,natCard_option',natCard_prog,natCard_QTS,card_rep,Nat.card_prod,Nat.card_fin]
  repeat' first | with_reducible apply const | with_reducible exact bothA.1 | with_reducible exact bothInit.1 | with_reducible exact bothPrep.1 | with_reducible exact bothPost.1 | with_reducible exact bothEnd.1 | with_reducible exact bothNop.1 | with_reducible exact blocksB | with_reducible exact lqB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem factor : Poly z (fun i => CBCR.RB i.p i.b i.n i.count) := by
  have he (i : Param) : (InlineFwd.H₀ (CBCR.HfR i.p i.b i.n i.count) 0).states = Fintype.card (CBCR.HfR i.p i.b i.n i.count 0).State + 1 := Fintype.card_option
  unfold CBCR.RB InlineFwd.fwdFactor0 linFactor linDescFactor fixFactor
  simp only [Fin.sum_univ_one,he]
  repeat' first | with_reducible apply const | with_reducible exact wordB | with_reducible exact lrB | with_reducible exact clockB | with_reducible exact cardB | with_reducible apply sizeB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
end Chain
end Foundations.ModeFactors
