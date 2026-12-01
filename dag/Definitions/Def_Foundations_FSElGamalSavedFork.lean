import Definitions.Def_Foundations_FSElGamalResponse

/-! # Decryption by resuming actual signed ElGamal parallel-CCA query prefixes
The retries use the native continuation and a dummy batch-decryption reply.
At the saved address the batch parser returns only Schnorr responses accepted
under the new challenge. Thus each successful retry supplies a real fork to the
previously compiled Schnorr extractor. -/
namespace Foundations.FSElGamalSavedFork
open Cslib SigabaNeo ROM SigmaProtocol DLog FSSavedRun FSCCASaved FiatShamirROMParallelCCA
open Probability OracleComp
open scoped ENNReal

variable (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params)
    (I : ROMPKE.Implementation) (b : Bool) (pk : Word)

noncomputable def resume (cut : Cut Query St Word) (c : Word) :=
  if c.length=p.chalLen then FSSavedRows.cont (observed h pp I b pk FSCCAPublicReplay.dummy)
    (fresh h) install (FSCCASaved.select (FSElGamalResponse.select P pk)) cut c else PMF.pure none

theorem row_eq (hlen : h.outLen=p.chalLen) (cut : Cut Query St Word) :
    FSMultiReplay.row h.outLen (resume P p h pp I b pk cut) =
    FSMultiReplay.row h.outLen (FSSavedRows.cont (observed h pp I b pk FSCCAPublicReplay.dummy)
      (fresh h) install (FSCCASaved.select (FSElGamalResponse.select P pk)) cut) := by
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  simp only [resume,if_pos ((BitString.length_of_mem_support_uniformList hc).trans hlen)]

theorem named (hv : P.Valid) (coins : ℕ) (cap : 2^p.chalLen ≤ P.q)
    (v : Schnorr.Stmt P) (e t c w : Word) (fr : Head Query St Word)
    (address : fr.1.2=FSElGamalResponse.address pk ((Schnorr.rel P).encY v) e t)
    (mem : some w ∈ (resume P p h pp I b pk (.inr fr) c).support) :
    Accepting (R:=Schnorr.rel P) p (SchnorrM.SchnorrImpl.impl P p coins) v t c w := by
  obtain ⟨q,s,k⟩ := fr
  simp only [resume,FSSavedRows.cont] at mem
  split at mem
  · rename_i hc
    split at mem
    · obtain ⟨out,_,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
      change out.2.2.bind (FSElGamalResponse.select P pk q.2 c)=some w at eq
      cases he : out.2.2 with
      | none => simp [he] at eq
      | some xs =>
        simp only [he,Option.bind_some] at eq
        obtain ⟨word,_,found⟩ := List.exists_of_findSome?_eq_some eq
        change q.2=_ at address
        rw [address] at found
        exact FSElGamalResponse.single_sound P hv p coins cap pk v e t c word w hc found
    · simp at mem
  · simp at mem

theorem decrypt {m : ℕ} (hv : P.Valid) (coins fuel secret : ℕ) (cap : 2^p.chalLen ≤ P.q)
    (fs : Fin m → FSElGamalBatch.Fork P) (fr : Fin m → Head Query St Word)
    (points : ∀ i, (fr i).1.2=FSElGamalResponse.address pk ((Schnorr.rel P).encY (fs i).v) (Schnorr.grp P (fs i).e.val) (fs i).t)
    (first : ∀ i, IsChal p (fs i).c ∧ Accepting (R:=Schnorr.rel P) p
      (SchnorrM.SchnorrImpl.impl P p coins) (fs i).v (fs i).t (fs i).c (fs i).z)
    (mem : (fun i => some ((fs i).d,some (fs i).w)) ∈
      (evalWith (fun i => FSMultiReplay.row p.chalLen (resume P p h pp I b pk (.inr (fr i))))
        (FSMultiReplay.batch (fun i => (fs i).c) fuel)).support) :
    FSElGamalBatch.batch P p coins (Schnorr.gen P ^ secret) (List.ofFn fs) =
      PMF.pure ((List.ofFn fs).map (FSElGamalBatch.decrypt P secret)) := by
  exact FSMultiReplay.decrypt_on_success P hv p coins fuel secret cap fs _ first
    (fun i c w => named P p h pp I b pk hv coins cap _ _ _ c w _ (points i)) mem

theorem failure (L : Batch) (A : Machine 3) (s : Session) (n : ℕ) :
    (FSReplayFailure.joint h.outLen n (paths h pp I b pk L (FSElGamalResponse.select P pk) A s)
      (fun _ => FSSavedRows.cont (observed h pp I b pk FSCCAPublicReplay.dummy) (fresh h)
        install (FSCCASaved.select (FSElGamalResponse.select P pk)))).toOuterMeasure
      {v | ∃ i, v i=true} ≤ A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) :=
  FSCCAPublicReplay.failure h pp I b pk L _ A s n

/-- The key and initial oracle state are those sampled jointly by the actual
ROM-PKE scheme. All retries use only the public key and dummy batch answers. -/
noncomputable def experiment (A : Machine 3) (n : ℕ) :=
  (ROMPKE.keyGen h pp I empty).bind fun keys =>
    let u := keys.1.1
    let s : Session := ⟨false,[],keys.2⟩
    FSReplayFailure.joint h.outLen n
      (paths h pp I b u (FiatShamirROMParallelCCA.decrypt h pp I keys.1.2)
        (FSElGamalResponse.select P u) A s) (fun _ => resume P p h pp I b u)

theorem keyAverage (hlen : h.outLen=p.chalLen) (A : Machine 3) (n : ℕ) :
    (experiment P p h pp I b A n).toOuterMeasure {v | ∃ i, v i=true} ≤
    A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  unfold experiment
  rw [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' k, ROMPKE.keyGen h pp I empty k *
          (A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))) := by
          apply tsum_le_tsum
          intro k
          apply mul_le_mul' le_rfl
          simpa only [FSReplayFailure.joint,row_eq P p h pp I b _ hlen] using
            failure P h pp I b k.1.1 (FiatShamirROMParallelCCA.decrypt h pp I k.1.2) A ⟨false,[],k.2⟩ n
       _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

end Foundations.FSElGamalSavedFork
