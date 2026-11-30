import Definitions.Def_Foundations_EtM_ImplP
import Definitions.Def_Foundations_EtM_RedCost
import Definitions.Def_Foundations_CW_TapeCost
import Definitions.Def_Foundations_Merkle_ProgramBounds
/-! # Uniform parameter coefficients for authenticated encryption
The size counts the target security level and the two encoded parameter words,
including the full lists of unary message lengths used by the length tests.
-/
set_option maxHeartbeats 2000000
namespace Foundations.EtMU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MerkleBounds
open EtMM EtMR CWR.Tape ElGamalM ElGamalM.ElG

structure Param where
  s : ℕ
  e : Cipher.Params
  m : MAC.Params

def z (i : Param) := i.s+(Cipher.paramsWord i.e).length+(MAC.paramsWord i.m).length
theorem eB : Poly z (fun i => (Cipher.paramsWord i.e).length) := linear fun i => by unfold z; omega
theorem mB : Poly z (fun i => (MAC.paramsWord i.m).length) := linear fun i => by unfold z; omega
theorem sB : Poly z (fun i => i.s) := linear fun i => by unfold z; omega
theorem keyE : Poly z (fun i => i.e.keyLen) := eB.of_le fun i => by change _ ≤ (EtMM.pwE i.e).length; rw [EtMM.len_pwE]; omega
theorem keyM : Poly z (fun i => i.m.keyLen) := mB.of_le fun i => by change _ ≤ (pwM i.m).length; rw [len_pwM]; omega
theorem lensE : Poly z (fun i => (encFinset i.e.msgLens).length) := eB.of_le fun i => by change _ ≤ (EtMM.pwE i.e).length; rw [EtMM.len_pwE]; omega
theorem lensM : Poly z (fun i => (encFinset i.m.msgLens).length) := mB.of_le fun i => by change _ ≤ (pwM i.m).length; rw [len_pwM]; omega
theorem maxE : Poly z (fun i => maxL i.e.msgLens) := lensE.of_le fun i => Finset.sup_le fun _ h => le_length_encFinset h
theorem slE : Poly z (fun i => SL i.e) := ((const 11).mul lensE).of_le fun i => by
  let h : CRHash.Params := ⟨0,i.e.msgLens,0⟩
  have hh := HashSignU.sum_msgLens_le h
  have hp := ((Finset.sort_perm_toList i.e.msgLens (· ≤ ·)).map (·+11)).sum_eq
  exact hp.le.trans hh
theorem wordA : Poly z (fun i => (w0 i.s i.e i.m).length) := by
  change Poly z (fun i => (EtMM.pwE (EtM.params i.s i.e i.m)).length)
  simp only [EtMM.len_pwE,EtM.params]
  exact ((((const 2).mul sB).add ((const 2).mul (keyE.add keyM))).add ((const 2).mul lensE)).add (const 3)

theorem fetchFitsW (n B c : ℕ) (w : List Bool) (hc : 2*n+5 ≤ c) (hw : w.length+1 ≤ c) :
    Fits (fetchP n w) B (fetchBound B c) := by
  unfold fetchP fetchBound
  apply fit_seq (fit_blank 2 (fit_seq (fit_lf (DHM.lf_emitW _ _) _ B)
    (fit_seq (fit_lf (DHM.lf_emitW _ _) _ _) (fit_seq (fit_coins _)
    (fit_lf (p := fetchRest n) ⟨lf_moveN _ _ _, trivial,trivial⟩ _ _))))
    (fit_lf (lf_nop' _) _ B)) (fit_lf (DHM.lf_emitW _ _) _ _)
  all_goals simp only [fetchRest,pcount,pcount_moveN,pcount_nop42,DHM.pcount_emitW,
    List.length_cons,List.length_nil,List.length_replicate]; omega


theorem fetchPoly {N : Param → ℕ} (hN : Poly z N) :
    Poly z (fun i => (fetchP (N i) (w0 i.s i.e i.m)).size) ∧
    Poly z (fun i => tF (N i) (w0 i.s i.e i.m)) := by
  let b (i : Param) := (w0 i.s i.e i.m).length+N i+2
  let c (i : Param) := 2*N i+5+(w0 i.s i.e i.m).length
  have hb : Poly z b := (wordA.add hN).add (const 2)
  have hc : Poly z c := (((const 2).mul hN).add (const 5)).add wordA
  have H i := fetchFitsW (N i) (b i) (c i) (w0 i.s i.e i.m) (by dsimp [c]; omega) (by dsimp [c]; omega)
  have hfstage {X Y : Param → ℕ} (x : Poly z X) (y : Poly z Y) : Poly z (fun i => stage (X i) (Y i)) :=
    ((const 60).mul ((x.add y).add (const 1))).mul (((const 2).mul (x.add y)).add (const 5))
  have hfcoin {X : Param → ℕ} (x : Poly z X) : Poly z (fun i => coinStage (X i)) :=
    (const 1000).mul ((x.add (const 1)).pow 2)
  have hh : Poly z (fun i => fetchBound (b i) (c i)) := by
    unfold fetchBound
    repeat' first | with_reducible apply hfstage | with_reducible apply hfcoin | with_reducible exact hb | with_reducible exact hc | with_reducible apply const | with_reducible apply Poly.add
  exact ⟨hh.of_le (fun i => (H i).1),hh.of_le (fun i => fits_time (H i) (fun _ => le_rfl))⟩
theorem cpa : Poly z (fun i => KCPA i.s i.e i.m) := by
  obtain ⟨hS,hT⟩ := fetchPoly keyM
  unfold KCPA PQC PZC kA kB kC kf PnC Lq
  repeat' first | with_reducible apply const | with_reducible exact maxE | with_reducible exact keyM | exact mB | with_reducible exact slE | exact wordA | with_reducible exact hS | with_reducible exact hT | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem ci : Poly z (fun i => KCI i.s i.e i.m) := by
  obtain ⟨hS,hT⟩ := fetchPoly keyE
  unfold KCI PQI PZI jA jB jC jf PnI LcE
  repeat' first | with_reducible apply const | with_reducible exact maxE | with_reducible exact keyE | exact eB | with_reducible exact slE | exact wordA | with_reducible exact hS | with_reducible exact hT | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem l1B : Poly z (fun i => EtMM.L1 i.s i.e i.m) := by
  unfold EtMM.L1
  repeat' first | with_reducible apply const | exact wordA | with_reducible exact keyE | with_reducible exact keyM | with_reducible exact lensE | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem capB : Poly z (fun i => EtMP.cap i.s i.e i.m) := by
  unfold EtMP.cap
  repeat' first | with_reducible apply const | with_reducible exact l1B | exact eB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem firstB : Poly z (fun i => (EtMP.firstM i.s i.e i.m).cost) := by
  have h : Poly z (fun i => GGMHM.KM*(EtMM.L1 i.s i.e i.m+60*EtMP.cap i.s i.e i.m+2*i.e.keyLen+(EtMM.pwE i.e).length+40)^2) := by
    repeat' first | with_reducible apply const | with_reducible exact l1B | with_reducible exact capB | with_reducible exact keyE | exact eB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  exact h.of_le (fun i => EtMP.cost_firstM ..)
theorem ppB : Poly z (fun i => Pp i.s i.e i.m) :=
  ((const 2).mul ((((((wordA.add eB).add mB).add keyE).add keyM).add lensE).add lensM)).add (const 10)
theorem implB : Poly z (fun i => EtMP.costK i.s i.e i.m) :=
  ((((const 500000).mul firstB).mul (const (500000^3*ElG.KM^2*15923000^2))).add (const KE)).mul
    ((ppB.add (const 3)).pow 16)
end Foundations.EtMU
