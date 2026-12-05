import Definitions.Def_Foundations_PKE_HybridAdmission
import Definitions.Def_Foundations_PKE_HybridPhase

/-! # Decryption on the common layout

The guard tests the capped ciphertext log before any host query. Admitted
queries reach the decryption channel exactly once. Both paths finish with the
original request and history, the reply on tape 1, and blank scratch tapes.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM EtMR

private theorem scan_pres {i : Fin 42} (hi : i = 2 ∨ i = 39 ∨ i = 36)
    (dec : Bool) (W : ℕ) : ∀ n, (admitScan dec W n).Preserves i
  | 0 => by rcases hi with rfl | rfl | rfl <;> simp [admitScan, Prog.Preserves, Prim.writes]
  | n+1 => by
    have h := scan_pres hi dec W n
    have h1 : (rdN 17 9 21 W).Preserves i := by
      apply HashSignS.pres_rdN <;> rcases hi with rfl | rfl | rfl <;> decide
    have h2 : (if dec then (.prim (.eq 39 17 22) : Prog 42) else .prim (.clear 22)).Preserves i := by
      cases dec <;> rcases hi with rfl | rfl | rfl <;> simp [Prog.Preserves, Prim.writes]
    rcases hi with rfl | rfl | rfl <;>
      simpa [admitScan, NumberKit.emitW, Prog.nop, Prog.Preserves, Prim.writes] using And.intro h1 (And.intro h2 h)

theorem admission_keeps (W n : ℕ) (dec : Bool) (v : Store 42) (i : Fin 42)
    (hi : i = 2 ∨ i = 39 ∨ i = 36) : (admission dec W n).run v i = v i := by
  apply run_eq_of_preserves _ (admission_cf ..)
  have h := scan_pres hi dec W n
  have a : (rdN 6 8 21 W).Preserves i := by
    apply HashSignS.pres_rdN <;> rcases hi with rfl | rfl | rfl <;> decide
  have b : (rdN 9 8 21 W).Preserves i := by
    apply HashSignS.pres_rdN <;> rcases hi with rfl | rfl | rfl <;> decide
  exact ⟨by rcases hi with rfl | rfl | rfl <;> simp [Prog.Preserves, Prim.writes], a,b,h⟩

def decPrep (W n lim : ℕ) : Prog 42 :=
  admission true W n ⨾
    .ifBit 29 (frmN 36 39 W ⨾ NumberKit.emitW 36 (List.replicate lim true)) (Prog.nop 2) ⨾
    keepP [2,29,36]

def decView (yes : Bool) (st w : List Bool) (lim : ℕ) : Store 42 :=
  if yes then Function.update (Function.update (lv [] st) 29 [true]) 36
    (MultiTapeTM.frame w ++ List.replicate lim true) else lv [] st

theorem decPrep_lf (W n lim : ℕ) : (decPrep W n lim).LoopFree :=
  ⟨admission_lf .., ⟨⟨lf_frmN .., DHM.lf_emitW ..⟩, trivial⟩, lf_keepP _⟩

theorem decPrep_cf (W n lim : ℕ) : (decPrep W n lim).CoinFree :=
  cf_seq2 (admission_cf ..) (cf_seq2 (cf_ifBit' (cf_seq2 (cf_frmN ..)
    (NumberKit.coinFree_emitW ..)) rfl) (cf_keepP _))

theorem run_decPrep (W n j lim : ℕ) (s : Private) (w : List Bool) (hw : w.length ≤ W)
    (ha : (schedule j s.2.length).length < W) (hl : (encodeTuple s.2).length < W)
    (he : ∀ c ∈ s.2, c.length < W) :
    (decPrep W n lim).run (Function.update (lv [] (stateWord j s)) 39 w) =
      decView (decide (s.2.length < n ∧ w ∉ s.2)) (stateWord j s) w lim := by
  let v := Function.update (lv [] (stateWord j s)) 39 w
  let z := (admission true W n).run v
  have hz := admission_result true W n j s v (by simp [v,lv]) (by simp [v,lv]) (by simp [v,lv])
    (by simp [v,lv]) (by simp [v,lv]) ha hl he
  change z 29 = _ at hz
  have h39 : z 39 = w := (admission_keeps W n true v 39 (by simp)).trans (by simp [v])
  have h2 : z 2 = stateWord j s := (admission_keeps W n true v 2 (by simp)).trans (by simp [v,lv])
  have h36 : z 36 = [] := (admission_keeps W n true v 36 (by simp)).trans (by simp [v,lv])
  unfold decPrep
  simp only [run_seq, run_ifBit]
  change (keepP [2,29,36]).run (if hd (z 29) then
    (NumberKit.emitW 36 (List.replicate lim true)).run ((frmN 36 39 W).run z)
    else (Prog.nop 2).run z) = _
  by_cases h : s.2.length < n ∧ w ∉ s.2
  · have hf : z 29 = [true] := by simpa [v,h] using hz
    rw [if_pos (by simp [hf,hd]), run_frmN (by decide) W z (by simpa [h39] using hw),
      NumberKit.run_emitW]
    simp only [decView, h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
    funext i
    rw [run_keepP]
    by_cases h2i : i = 2 <;> by_cases h29i : i = 29 <;> by_cases h36i : i = 36 <;>
      simp [h2i,h29i,h36i,h39,h2,h36,hf,Function.update_apply,lv]
  · have hf : z 29 = [] := by simpa [v,h] using hz
    rw [if_neg (by simp [hf,hd]), run_nop]
    simp only [decView, h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
    funext i
    rw [run_keepP]
    by_cases h2i : i = 2 <;> by_cases h29i : i = 29 <;> by_cases h36i : i = 36 <;>
      simp [h2i,h29i,h36i,h39,h2,h36,hf,lv]

noncomputable def decLimit (W n lim B : ℕ) :=
  timeBoundT (decPrep W n lim) (fun _ => B) + takeTime W +
    (queryTime W lim + timeBoundT (SchnorrIDR.fC false) (fun _ => B) + 2)

noncomputable def decRoutine (M : Machine) (W n lim B : ℕ) : Relay.FwdRoutine (nT M) 2 :=
  fwdF (((takePhase (Op := Fin 2) W (eT M)).seq (viewM M (decPrep W n lim))).seq
    (MultiTapePTM.branch (eW M 29)
      ((queryPhase (1 : Fin 2) (eQ M)).seq (viewM M (SchnorrIDR.fC false)))
      (Turing.MultiTapePTM.ofDeterministic (Tape.haltTM _)))) (decLimit W n lim B)


theorem decRoutine_law {τ : Type} (O : Fin 2 × List Bool → StateT τ PMF (List Bool))
    (M : Machine) (W n j lim B : ℕ) (s : Private) (w : List Bool) (hw : w.length ≤ W)
    (ha : (schedule j s.2.length).length < W) (hl : (encodeTuple s.2).length < W)
    (he : ∀ c ∈ s.2, c.length < W) (hs : (stateWord j s).length ≤ B)
    (hb : 2 * w.length + 1 + lim ≤ B) :
    Relay.FwdRuns O (decRoutine M W n lim B) (Inline.layout w [] (stateWord j s)) (fun u =>
      if s.2.length < n ∧ w ∉ s.2 then (O (1,w) u).map fun r =>
        (Inline.layout w (r.1.take lim) (stateWord j s), r.2)
      else PMF.pure (Inline.layout w [] (stateWord j s), u)) := by
  let st := stateWord j s
  let P := decPrep W n lim
  let C := SchnorrIDR.fC false
  let U := timeBoundT C (fun _ => B)
  let t := queryTime W lim + U + 1
  let v := decView (decide (s.2.length < n ∧ w ∉ s.2)) st w lim
  have h0 := atPrefix M W w st (by omega)
  have h1 := atView M P (decPrep_lf ..) (decPrep_cf ..) B w
    (Function.update (lv [] st) 39 w) (fits_upd (fits_lv (by simp) hs) 39 (by omega))
  rw [show P.run (Function.update (lv [] st) 39 w) = v from run_decPrep W n j lim s w hw ha hl he] at h1
  have h01 := thenPure h0 h1
  let d : Call (n := nT M) := if s.2.length < n ∧ w ∉ s.2 then
    (fun r : List Bool => G M w (lv (r.take lim) st)) <$> ProbOracleComp.query (1,w)
    else pure (G M w (lv [] st))
  have h2 : AtStore (MultiTapePTM.branch (eW M 29)
      ((queryPhase (1 : Fin 2) (eQ M)).seq (viewM M C))
      (MultiTapePTM.ofDeterministic (Tape.haltTM _))) (t + 1) (G M w v) d := by
    by_cases ok : s.2.length < n ∧ w ∉ s.2
    · have hf : G M w v (eW M 29) ≠ [] := by simp [v,decView,ok]
      apply MultiTapePTM.RunsWords.branch_ne_nil _ _ hf
      apply MultiTapePTM.RunsWords.mono (time := queryTime W lim + U) _ (by unfold t; omega)
      have q := atQuery M 1 lim W w w v (by simp [v,decView,ok]) hw
        (by simp [v,decView,ok,lv]) (by simp [v,decView,ok,lv])
      let g : Store (nT M) → Call (n := nT M) := fun z =>
        pure (G M w (lv (z (eW M 37)) st))
      have hq := thenDraw (ProbOracleComp.query (1,w))
        (fun r : List Bool => G M w (Function.update v 37 (r.take lim))) g q (m' := viewM M C)
        (t' := U) (by
          intro r
          have hv : Fits v (fun _ => B) := by
            unfold v decView; simp only [decide_eq_true ok, ite_true]
            apply fits_upd (fits_upd (fits_lv (by simp) hs) 29 (by simp; omega))
            simpa using hb
          have h := atView M C (SchnorrIDR.lf_fC false) (SchnorrIDR.cf_fC false) B w
            (Function.update v 37 (r.take lim))
            (fits_upd hv _ ((List.length_take_le ..).trans (by omega)))
          rw [show C.run (Function.update v 37 (r.take lim)) = lv (r.take lim) st from
            SchnorrIDR.run_fC false _ st _ (by simp [v,decView,ok,lv]) (by simp)] at h
          simpa [g,U] using h)
      simpa [d,ok,g,bind_pure_comp] using hq
    · have hf : G M w v (eW M 29) = [] := by simp [v,decView,ok,lv]
      apply MultiTapePTM.RunsWords.branch_nil _ _ hf
      have h : AtStore (MultiTapePTM.ofDeterministic (Tape.haltTM (nT M))) 1 (G M w v) (pure (G M w v)) :=
        Tape.runsWords_of_runFrom (Tape.haltTM_runFrom [] (G M w v) [])
      simpa [v,decView,ok,d] using h.mono (time' := t) (by unfold t; omega)
  have hal := thenPure h01 h2
  have ht : takeTime W + timeBoundT P (fun _ => B) + (t + 1) = decLimit W n lim B := by
    unfold decLimit t U P C; omega
  rw [ht] at hal
  have hf := fwdRuns_of_sruns O _ _ (P := fun z => z = G M w (lv [] st))
    (F := fun _ => d) (by rintro _ rfl; exact hal) _ rfl
  by_cases ok : s.2.length < n ∧ w ∉ s.2
  · have hmap : Prod.map (fun r : List Bool => G M w (lv (r.take lim) st)) (@id τ) =
        fun r => (G M w (lv (r.1.take lim) st), r.2) := by funext r; cases r; rfl
    simpa [decRoutine, layout_G, d, ok, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, hmap] using hf
  · simpa [decRoutine, layout_G, st, d, ok, ProbOracleComp.runWith_pure] using hf


theorem decRoutine_joint (p : Params) (impl : Impl sig) (A : Machine 2) (M : Machine) (j : ℕ)
    (pk sk : List Bool) (b : Bool) (w : List Bool) (s : Private)
    (hw : w.length ≤ (driver p impl A).time) (hs : bounded p impl A.time s) :
    let W := fieldCap p impl A j
    let B := 6 * W + cost impl + 4
    let O := ccaOracle p impl true b pk sk
    Relay.FwdRuns O (decRoutine M W A.time (cost impl + 1) B) (Inline.layout w [] (stateWord j s))
      (fun t => (joint p impl j A.time O (1,w) (s,t)).map
        fun r => (Inline.layout w r.1 (stateWord j r.2.1), r.2.2)) := by
  dsimp only
  let W := fieldCap p impl A j
  have hw' : w.length ≤ W := by unfold W fieldCap; omega
  obtain ⟨ha,hl,hk⟩ := fields_fit p impl A j s hs
  have he : ∀ c ∈ s.2, c.length < W := by
    intro c hc
    have h := hs.2.2 c hc
    have h' := Nat.le_mul_of_pos_left (2 * (cost impl + 1) + 1) (Nat.succ_pos A.time)
    simp only [Nat.succ_eq_add_one] at h'
    unfold W fieldCap; omega
  have hst : (stateWord j s).length ≤ 6 * W + cost impl + 4 := by
    simp only [stateWord, encodeTuple_cons, encodeTuple_nil, List.length_append, length_frame,
      List.length_nil]
    unfold W; omega
  let O := ccaOracle p impl true b pk sk
  have hr := decRoutine_law O M W A.time j (cost impl + 1) _ s w hw' ha hl he hst (by omega)
  convert hr using 1
  funext t
  by_cases hn : s.2.length < A.time
  · by_cases hm : w ∈ s.2
    · simp [joint,capped,hn,handler,encOp,hm,attach]
    · simp only [joint, show (1 : Fin 4).val < 2 by decide, ↓reduceDIte, capped, hn,
        handler, show (⟨(1 : Fin 4).val, by decide⟩ : Fin 2) ≠ encOp by decide,
        hm, ↓reduceIte, PMF.map_comp, Function.comp_def, attach, not_false_eq_true, and_self]
      apply Cslib.Probability.PMF.map_congr_on_support
      intro r hr
      simp [List.take_of_length_le (host_bound p impl pk sk b (1,w) t r hr)]
  · simp [joint,capped,hn,attach]

end Foundations.PKE.HybridRelay
