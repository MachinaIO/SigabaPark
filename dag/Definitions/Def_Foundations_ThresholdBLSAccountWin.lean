import Definitions.Def_Foundations_ThresholdBLSAccountMachine
import Definitions.Def_Foundations_ThresholdBLSAccountCandidate
import Definitions.Def_Foundations_ThresholdBLSQuota

/-! A successful raw frame yields an eligible ordinary BLS forgery through the physical terminal transaction. -/
namespace Foundations.ThresholdBLSAccountWin
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape
open ThresholdBLSAccountMachine (capped)
variable (P : Certified.Params) {N : ℕ} {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

def record (a : Fin N → F P) (v : Fin N) (view : W) :=
  encodeTuple [[],SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) (ThresholdBLSFraming.leak P v a),view]

theorem cap_host (a : F P) (H : M → F P) (Q : ℕ) :
    capped (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H)) (g1Width P)=
      BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H) := by
  funext z log
  unfold capped BLSForgery.handler
  split
  · simp
  next m e =>
    have hs : (P.val.g1 (a.val*(H m).val%P.val.q)).length=g1Width P := CurvePoint.point_len ..
    have hh : (P.val.g1 (H m).val).length=g1Width P := g1_len P (H m)
    split <;> (try split) <;> simp [Function.comp_def,ThresholdBLSLinear.scalar,List.take_of_length_le,hh.le,hs.le,encode]

theorem decode (m : M) : decodeBy code (code m)=some m := by
  classical
  unfold decodeBy
  split
  next h => exact congrArg some (code.injective (Classical.choose_spec h))
  next h => exact (h ⟨m,rfl⟩).elim

theorem terminal (a : Fin N → F P) (v : Fin N) (t Q B K : ℕ) (H : M → F P)
    (raw view : W) (log : List M)
    (win : ThresholdBLSFraming.won P v t a H (ThresholdBLSAccountSource.output code N raw,log))
    (hq : raw.length ≤ ThresholdBLSAccountPorts.inputCap B)
    (hk : 2*g1Width P+4*raw.length+4*(record P a v view).length+6≤K) :
    let o := ThresholdBLSAccountSource.output code N raw
    let O := BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H)
    ThresholdBLSAccountPorts.terminal B (g1Width P) (ThresholdBLSAccountFinish.tail P N K).M O raw
      (record P a v view) log=PMF.pure (encodeTuple [code o.1,sign P (a v) (H o.1)],([]:W),log) := by
  intro o O
  have hraw := ThresholdBLSAccountCandidate.wire code v raw win.2.1
  change raw=encodeTuple [code o.1,List.ofFn (fun i : Fin N => decide (i∈o.2.1)),o.2.2] at hraw
  have msg : (ThresholdBLSAccountWires.message (ThresholdBLSAccountPorts.inputCap B)).M.run raw=PMF.pure (code o.1) := by
    rw [hraw]
    exact ThresholdBLSAccountWires.message_run _ _ _ _ (hraw ▸ hq)
  have hh : O (1,code o.1) log=PMF.pure (encode P (H o.1),log) := by
    simp [O,BLSForgery.handler,decode,Function.comp_def,ThresholdBLSLinear.scalar,encode]
  have len := g1_len P (H o.1)
  have fit : (encodeTuple [encode P (H o.1),encodeTuple [raw,record P a v view]]).length≤K := by
    simp [GGM.length_encodeTuple',len] at *;omega
  have tail := ThresholdBLSAccountFinish.tail_run P N K a v o.2.1 t (H o.1) (code o.1) o.2.2 view win.2.2 win.2.1
  rw [ThresholdBLSAccountPorts.terminal,msg,PMF.pure_bind,hh,PMF.pure_bind,List.take_of_length_le len.le]
  have good : (ThresholdBLSAccountFinish.tail P N K).M.run
      (encodeTuple [encode P (H o.1),encodeTuple [raw,record P a v view]])=PMF.pure (encodeTuple [code o.1,sign P (a v) (H o.1)]) := by
    rw [hraw] at fit ⊢
    exact tail fit
  rw [good,PMF.pure_map]

theorem eligible (a : F P) (H : M → F P) (m : M) (log : List M) (Q : ℕ) (fresh : m∉log) (quota : log.length≤Q) :
    BLSMarking.eligible Q (BLSForgery.finish P code (scalar P a) (scalar P ∘ H)
      (encodeTuple [code m,sign P a (H m)]) log) := by
  classical
  have parsed : decodeArgs 2 (encodeTuple [code m,sign P a (H m)])=some [code m,sign P a (H m)] := CPACipher.decodeArgs_encodeTuple [code m,sign P a (H m)]
  have valid : BLSArithmetic.Accepts P (scalar P a) (scalar P (H m)) (sign P a (H m)) := (valid_iff P a (H m) _).2 rfl
  simp only [BLSForgery.finish,parsed,decode,Function.comp_def,if_pos valid,BLSMarking.eligible]
  exact ⟨by simpa using fresh,(List.toFinset_card_le _).trans quota⟩

end Foundations.ThresholdBLSAccountWin
