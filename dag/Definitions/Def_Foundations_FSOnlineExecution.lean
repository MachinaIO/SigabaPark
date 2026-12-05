import Definitions.Def_Foundations_FSOnlineReply
import Definitions.Def_Foundations_FSOnlineSound

/-! # Complete bounded ROM execution of the interactive soundness reply service
The same capacity is used throughout the run. Each supported verifier response
has the prescribed challenge length, so installing it increases the cache by
at most one entry. Oversized requests preserve the ordinary public log.
The equality includes the final recorded address, verifier reply and ROM state. -/
namespace Foundations.FSOnlineExecution
open SigabaNeo Cslib ROM FiatShamirROMSound FSSavedRun FSHistorySound FSSoundDispatch
variable (h : ROM.Params) (v : Word → PMF Word)
noncomputable def selected (N : ℕ) (sel : Bool) (q : Port) (s : St) :=
  if q.2.length≤h.maxInput then FSOnlineReply.answer h v N (FSPrefixSpace.room h N) sel q s
  else PMF.pure ([],record true s.1 q.2,s.2)
def Width := ∀ q,∀ c ∈ (v q).support,c.length=h.outLen
theorem correct (N : ℕ) (sel : Bool) (q : Port) (s : St) (ok : FSLocalHash.Good h N s.1) (width : Width h v) :
    selected h v N sel q s=reply h v sel q s := by
  by_cases ql : q.2.length≤h.maxInput
  · rw [selected,if_pos ql];apply FSOnlineReply.law _ _ _ _ _ _ _ ok
    · unfold FSPrefixSpace.room;omega
    · have := ok.2;unfold FSPrefixSpace.room;omega
    · intro c hc;rw [width _ c hc];unfold FSPrefixSpace.room;omega
  · simp [selected,reply,fresh,ql,O,ROM.hash]
private theorem support (sel : Bool) (q : Port) (s : St) (r : Word × St) (width : Width h v)
    (hr : r ∈ (reply h v sel q s).support) : (r.1,r.2.1) ∈ (O h q s.1).support := by
  unfold reply at hr
  split at hr
  · rename_i hit
    have fr := (Bool.and_eq_true_iff.mp hit).2
    rw [draw h q s.1 fr]
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact (PMF.mem_support_map_iff ..).mpr ⟨c,BitString.mem_support_uniformList_iff.mpr (width _ _ hc),rfl⟩
  · obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;exact ha
noncomputable def native (N j : ℕ) := FSPhaseDispatch.host j (0 : Fin 1)
  (fun (q : Port) (s : St) => match q.2.reverse with
   | _::sel::bits => selected h v N sel (q.1,bits.reverse) s
   | _ => PMF.pure ([],s))
theorem wire (N j : ℕ) (r : Fin (j+2)) (q : Port) (s : St) :
    native h v N j q (r,s)=
      (selected h v N (decide (r.val=1)) q s).map (fun a => (a.1,FSPhaseDispatch.next 0 q.1 r,a.2)) := by
  obtain ⟨o,w⟩ := q;obtain rfl : o=0 := Subsingleton.elim ..
  simp [native,FSPhaseDispatch.host,FSPhaseDispatch.tag,FSPhaseDispatch.next]
theorem run {α : Type} (N j : ℕ) (P : Split.Prog Port Word α) {k : ℕ} (qb : P.IsQueryBounded k)
    (i : ℕ) (fit : i+k≤N) (r : Fin (j+2)) (s : St) (ok : FSLocalHash.Good h i s.1) (width : Width h v) :
    ProbOracleComp.runWith (native h v N j) P (r,s)=ProbOracleComp.runWith (FSOnlineSound.one h v j) P (r,s) := by
  induction qb generalizing i s r with
  | pure => rfl
  | liftBind op k _ _ ih =>
    cases op with
    | inl c =>
      change ProbOracleComp.runWith _ (.liftBind (.inl c) k) _ = ProbOracleComp.runWith _ (.liftBind (.inl c) k) _
      rw [Split.runWith_liftBind_inl,Split.runWith_liftBind_inl];apply congrArg (PMF.bind _);funext a
      exact ih a i fit r s ok
    | inr q =>
      obtain ⟨o,w⟩ := q;obtain rfl : o=0 := Subsingleton.elim ..
      let Q : Split.Prog Port Word α := .liftBind (.inr (0,w)) k
      change ProbOracleComp.runWith _ Q _ = ProbOracleComp.runWith _ Q _
      dsimp only [Q]
      simp only [Split.runWith_liftBind_inr,wire,correct h v N _ _ s (FSLocalHash.mono h (by omega) ok) width,
        FSOnlineSound.one,FSPhaseDispatch.host,at_tag,PMF.bind_map]
      rw [at_tag h v r (0,w) s]
      apply Probability.PMF.bind_congr_on_support;intro a ha
      exact ih a.1 (i+1) (by simp at fit;omega) _ _ (FSLocalHash.grow h _ s.1 i ok _ (support h v _ _ _ a width ha))
end Foundations.FSOnlineExecution
