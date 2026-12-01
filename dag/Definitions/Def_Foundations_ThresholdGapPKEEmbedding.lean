import Definitions.Def_Foundations_ThresholdGapPKEChallenge
import Definitions.Def_Foundations_ThresholdDecAdaptiveRun

/-! Adjacent ciphertext hybrids for a guessed exposure set. The single
ordinary CCA adversary makes its left/right query, retains the resulting
ciphertext, and serves arbitrary adaptive partial-decryption queries. -/
namespace Foundations.ThresholdGapPKEEmbedding
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEChallenge
open GenericThresholdDec (words sp)
open GenericThresholdDecC GenericThresholdDecC.Adaptive
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
def ids (J : Finset (Fin p.n)) := J.image (fun i => i.val+1)
theorem mem_ids (J : Finset (Fin p.n)) (j : Fin p.n) : j.val+1∈ids p J ↔ j∈J := by
  simp [ids,Fin.val_inj]

noncomputable def attack (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (pk m d : Word)
    (others : Fin p.n → Word) (A : Word → Program p.n Word Word Word Bool) : ProbOracleComp Base Bool := do
  let r ← challenge p b S E k j (ids p J) pk m d
  let z ← adapt p.t L d (raw b E J j others (r.2.headD ([],[])).1 d) (A r.1) L
  return observe J z

noncomputable def hybrid (k cut : ℕ) (J L : Finset (Fin p.n)) (pk m d : Word) (sk : Fin p.n → Word)
    (A : Word → Program p.n Word Word Word Bool) :=
  (SecretSharing.share (Z:=words) (sp p) S m).bind fun w =>
    (Hybrid.batch p b E pk d (fun i => Hybrid.component k cut (ids p J) i (share p.n w i))).bind fun cs =>
      (ProbOracleComp.runWith (oracle p.t L d [] (actual b E sk)) (A (encodeTuple cs)) L).map (observe J)

theorem adjacent (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (hj : j∉J) (pk m d : Word)
    (sk others : Fin p.n → Word) (keys : ∀ i,i≠j → others i=sk i) (A : Word → Program p.n Word Word Word Bool)
    (bit : Bool) (hc : PKE.Correct b E) (hk : (share p.n pk (j+1),sk j)∈(PKE.keyGen b E).support)
    (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Domain p b S) :
    (ProbOracleComp.runWith (PKE.ccaOracle b E false bit (share p.n pk (j+1)) (sk j))
      (attack p b S E k j J L pk m d others A) []).map Prod.fst =
    hybrid p b S E k (if bit then j.val+1 else j.val) J L pk m d sk A := by
  let O := PKE.ccaOracle b E false bit (share p.n pk (j+1)) (sk j)
  have out := encrypt_law p b S E k j (ids p J) (fun h => hj ((mem_ids p J j).mp h))
    pk (sk j) m d hm bit [] width (fun w hw => legal m d hm hd w hw j)
  simp only [attack,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,challenge_run,PMF.bind_map,PMF.map_bind]
  simp only [List.map_nil] at out
  rw [out]
  unfold hybrid
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,List.nil_append,List.map_nil]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  apply Probability.PMF.bind_congr_on_support
  intro cs hcs
  let star := cs.getD j []
  let y := Hybrid.component k (if bit then j.val+1 else j.val) (ids p J) (j+1) (share p.n w (j+1))
  have hs := component_support p b E pk d _ cs hcs j
  have msg := legal m d hm hd w hw j
  have len := Hybrid.query_lengths p S k width m d hm w hw j
  have fill : PKE.IsMsg b (encodeTuple [d,Hybrid.fill k]) := by unfold PKE.IsMsg HasLen at msg ⊢;rwa [←len]
  have good : PKE.IsMsg b (encodeTuple [d,y]) := by
    cases bit <;> simp [y,Hybrid.component,mem_ids,hj,fill,msg]
  have wit : Hybrid.Witnessed b E (share p.n pk (j+1)) [(star,d)] := by
    intro u v h
    obtain eq := List.mem_singleton.mp h
    cases eq
    exact ⟨y,good,hs⟩
  have hh := execution p.t L d O [star] (restricted J d [] (actual b E sk))
    (raw b E J j others star d) (answer b E hc J j hj _ sk others keys hk star d bit wit) (A (encodeTuple cs)) L
  rw [PMF.map_bind]
  change ((ProbOracleComp.runWith O (adapt p.t L d (raw b E J j others star d) (A (encodeTuple cs)) L) [star]).bind _)=_
  rw [hh,PMF.bind_map]
  simp only [Function.comp_def,PMF.pure_map,PMF.bind_pure_comp]
  exact (slice J L p.t d [] (actual b E sk) (A (encodeTuple cs)) L).symm

end Foundations.ThresholdGapPKEEmbedding
