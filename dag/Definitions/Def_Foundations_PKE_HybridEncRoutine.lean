import Definitions.Def_Foundations_PKE_HybridEncBranches

/-! # The encryption forwarding routine of the single-challenge hybrid -/

namespace Foundations.PKE.HybridRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM EtMR

def inputCap (W : ℕ) := 6 * W + 3

noncomputable def resultCap (p : Params) (W n lim : ℕ) :=
  inputCap W + pcount (encPrep p W n lim) + lim

noncomputable def localTime (M : Machine) (W B : ℕ) :=
  machTime M + timeBoundT (postReply W 41) (fun _ => B)

noncomputable def hostTime (W lim B : ℕ) :=
  queryTime W lim + timeBoundT (postReply W 37) (fun _ => B)

noncomputable def encTime (M : Machine) (p : Params) (W n lim : ℕ) :=
  let B := resultCap p W n lim
  takeTime W + timeBoundT (encPrep p W n lim) (fun _ => inputCap W) +
    (hostTime W lim B + (localTime M W B + 2) + 1)

noncomputable def encRoutine (M : Machine) (p : Params) (W n lim : ℕ) : Relay.FwdRoutine (nT M) 2 :=
  fwdF (((takePhase (Op := Fin 2) W (eT M)).seq (viewM M (encPrep p W n lim))).seq
    (MultiTapePTM.branch (eW M 29) (forwardPath M W)
      (MultiTapePTM.branch (eW M 28) (localPath M W) (MultiTapePTM.ofDeterministic (Tape.haltTM _)))))
    (encTime M p W n lim)

theorem encRoutine_joint (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ) (pk sk : List Bool)
    (b : Bool) (w : List Bool) (s : Private) (hw : w.length ≤ (driver p impl A).time)
    (hs : bounded p impl A.time s) :
    let M := localEnc impl
    let W := fieldCap p impl A j
    let O := ccaOracle p impl true b pk sk
    Relay.FwdRuns O (encRoutine M p W A.time (cost impl + 1)) (Inline.layout w [] (stateWord j s))
      (fun t => (joint p impl j A.time O (0,w) (s,t)).map
        fun r => (Inline.layout w r.1 (stateWord j r.2.1), r.2.2)) := by
  intro M W O
  let st := stateWord j s
  let lim := cost impl + 1
  let P := encPrep p W A.time lim
  let B := resultCap p W A.time lim
  let right := decide (s.2.length < j)
  let f := (prepare p right W).run (ElGamalE.sIn st w)
  let I := f 3
  let ok := s.2.length < A.time ∧ f 5 ≠ []
  let v := P.run (Function.update (lv [] st) 39 w)
  let d : Call (n := nT M) := if ok then if s.2.length = j then
    (fun r : List Bool => replyStore M j s w (r.take lim)) <$> ProbOracleComp.query (0,w)
    else replyStore M j s w <$> ProbOracleComp.sample (drawLocal M I)
    else pure (G M w (lv [] st))
  have hw' : w.length ≤ W := by unfold W fieldCap; omega
  obtain ⟨ha,hl,hk⟩ := fields_fit p impl A j s hs
  have he : ∀ c ∈ s.2, c.length < W := by
    intro c hc; have hh := hs.2.2 c hc
    have h' := Nat.le_mul_of_pos_left (2*(cost impl + 1)+1) (Nat.succ_pos A.time)
    simp only [Nat.succ_eq_add_one] at h'
    unfold W fieldCap; omega
  have hst : st.length ≤ inputCap W := by
    simp only [st, stateWord, encodeTuple_cons, encodeTuple_nil, List.length_append, length_frame,
      List.length_nil, inputCap,W]; omega
  have hv0 := fits_upd (fits_lv (a := []) (by simp) hst) 39 (show w.length ≤ inputCap W by unfold inputCap; omega)
  have h0 := atPrefix M W w st (by omega)
  have h1 := atView M P (encPrep_lf ..) (encPrep_cf ..) (inputCap W) w _ hv0
  have hv : Fits v (fun _ => B) := by
    apply (fits_const_iff _ _).mpr
    have h := lenBound_spec P _ _ ((fits_const_iff _ _).mp hv0) v (by
      simp only [law_cf P (encPrep_cf ..), PMF.mem_support_pure_iff]; rfl)
    exact h.trans ((lenBound_le_pcount P (encPrep_lf ..) _).trans (Nat.le_add_right _ lim))
  have h01 := thenPure h0 h1
  have hB : lim ≤ B := by unfold B resultCap; omega
  have hvform : v = if ok then if s.2.length = j then decView true st w lim else localView st I
      else lv [] st := run_encPrep p W A.time j lim s w ha hl he hw'
  have hE : (if f 5 = [] then none else some (M.run I)) = encAnswer p impl right s.1 w :=
    prepare_enc_bounded p impl A j right s hs w hw
  let lt := localTime M W B
  let ft := hostTime W lim B
  have h2 : AtStore (MultiTapePTM.branch (eW M 29) (forwardPath M W)
      (MultiTapePTM.branch (eW M 28) (localPath M W) (MultiTapePTM.ofDeterministic (Tape.haltTM _))))
      (ft + (lt + 2) + 1) (G M w v) d := by
    by_cases ho : ok
    · by_cases hj : s.2.length = j
      · have hvr : v = decView true st w lim := by simpa [ho,hj] using hvform
        apply MultiTapePTM.RunsWords.branch_ne_nil _ _ (by simp [hvr,decView])
        rw [hvr]
        have h := atForwardPath p impl A j B M s hs w hw' (hvr ▸ hv) hB
        exact (show AtStore _ ft _ d by simpa only [d,ho,hj,ite_true,ft,hostTime,W,st,lim] using h).mono (by omega)
      · have hvr : v = localView st I := by simpa [ho,hj] using hvform
        have hμ : encAnswer p impl right s.1 w = some (M.run I) := by
          rw [← hE,if_neg ho.2]
        apply MultiTapePTM.RunsWords.branch_nil _ _ (by simp [hvr,localView,lv])
        apply MultiTapePTM.RunsWords.mono (time := lt+1) _ (by omega)
        apply MultiTapePTM.RunsWords.branch_ne_nil _ _ (by simp [hvr,localView])
        rw [hvr]
        have h := atLocalPath p impl A j B M s hs w I (hvr ▸ hv) hB
          (encAnswer_bound p impl s.1 w right _ hμ)
        simpa only [AtStore,d,ho,hj,ite_true,ite_false,lt,localTime,W,st] using h
    · have hvr : v = lv [] st := by simpa [ho] using hvform
      apply MultiTapePTM.RunsWords.branch_nil _ _ (by simp [hvr,lv])
      apply MultiTapePTM.RunsWords.mono (time := lt+1+1) _ (by omega)
      apply MultiTapePTM.RunsWords.branch_nil _ _ (by simp [hvr,lv])
      have h : AtStore (MultiTapePTM.ofDeterministic (Tape.haltTM (nT M))) 1 (G M w v) (pure (G M w v)) :=
        Tape.runsWords_of_runFrom (Tape.haltTM_runFrom [] (G M w v) [])
      simpa only [d,ho,ite_false,hvr] using h.mono (time' := lt+1) (by omega)
  have h := thenPure h01 h2
  have hf := fwdRuns_of_sruns O _ _ (P := fun z => z = G M w (lv [] st)) (F := fun _ => d)
    (by rintro _ rfl; exact h) _ rfl
  have hLaw (t : History) : ProbOracleComp.runWith O d t =
      ((joint p impl j A.time O (0,w) (s,t)).map
        fun r => (Inline.layout (m := 42 + mTapes M) w r.1 (stateWord j r.2.1),r.2.2)) := by
    simp only [joint,show (0 : Fin 4).val < 2 by decide,↓reduceDIte,capped]
    by_cases hn : s.2.length < A.time
    · rw [if_pos hn]
      simp only [handler, show (⟨(0 : Fin 4).val, by decide⟩ : Fin 2) = encOp by rfl,ite_true]
      by_cases hvf : f 5 = []
      · have hno : encAnswer p impl right s.1 w = none := by rw [← hE,if_pos hvf]
        have hval : valid p w = false := by rw [valid_eq p impl right s.1 w,hno]; rfl
        have hnok : ¬ok := fun ho => ho.2 hvf
        simp only [d,if_neg hnok,ProbOracleComp.runWith_pure]
        change encAnswer p impl (decide (s.2.length < j)) s.1 w = none at hno
        by_cases hj : s.2.length = j
        · rw [if_pos hj,if_neg (by simp [hval])]
          simp [layout_G,st,attach]
        · rw [if_neg hj,hno]
          simp [layout_G,st,attach]
      · have hsome : encAnswer p impl right s.1 w = some (M.run I) := by rw [← hE,if_neg hvf]
        have hval : valid p w = true := by rw [valid_eq p impl right s.1 w,hsome]; rfl
        have hok : ok := ⟨hn,hvf⟩
        simp only [d,if_pos hok]
        by_cases hj : s.2.length = j
        · simp only [hj,hval,ite_true,
            ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.map_comp,Function.comp_def,
            replyStore,layout_G,attach]
          apply Probability.PMF.map_congr_on_support
          intro r hr
          change (G M w (lv (r.1.take lim) (stateWord j (s.1,s.2 ++ [r.1.take lim]))),r.2) = _
          simp [List.take_of_length_le (host_bound p impl pk sk b (0,w) t r hr),lim]
        · simp only [if_neg hj]
          change _ = PMF.map _ (PMF.map _ (match encAnswer p impl right s.1 w with
            | some μ => μ.map fun c => (c, s.2 ++ [c], t)
            | none => PMF.pure ([], s.2,t)))
          rw [hsome]
          simp only [d,ok,hn,hvf,hj,not_false_eq_true,and_self,ite_true,ite_false,
            ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,PMF.map_comp,Function.comp_def,
            layout_G,attach,replyStore]
          rfl
    · simp [d,ok,hn,attach,layout_G,st]
  rw [funext hLaw] at hf
  simpa only [encRoutine,encTime,layout_G,ft,lt,P,B,lim,st] using hf

end Foundations.PKE.HybridRelay
