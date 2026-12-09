import Definitions.Def_Foundations_HashSign_HHKZ

/-!
# Hash-and-sign (Theorem 13.1): the closed handler machine of `B_H` and its law

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). For every capacity `N` the closed machine

  `handM = A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨S⟩ ⨟ Z`   (`Machine.andThenLin`, `⟨M⟩ = Carry.onFirst M F`)

(stages `A`: `Def_Foundations_HashSign_HHA`; `K`, `Z`: `Def_Foundations_HashSign_HHKZ`) realizes
the handler law `hF (some N)` of `B_H` (`Def_Foundations_HashSign_HOracle`) on
`encodeTuple [C, encH st]` (`run_handM`; the law of `HashSignH.HandlerSpec`). It always runs `H` on
`(pwH, Λ, C)` and `S` on `(pwS, sk, h)`; the stage `Z` keeps the signature only when the flag is up
and `C` is a message (`bm`), and appends `(C, h)` to the log only when moreover the log has fewer
than `N` entries (`ba`). In the other cases the runs of `H` and `S` are discarded
(`PMF.bind_const`).

The bounds: `W = Nb λ pS pH s hI + EH N + 2` for the words, `F = 16 W` for the frames.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignHH

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.HashSignLoops Foundations.HashSignM Foundations.HashSignH

section Mach

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig) (N : ℕ)

/-- The word bound. -/
def WH : ℕ := Nb secBits pS pH s hI + EH pH s hI N + 2

/-- The frame bound. -/
def FH : ℕ := 16 * WH secBits pS pH s hI N

/-- The message lengths of `H`, sorted. -/
noncomputable def lsH : List ℕ := pH.msgLens.sort (· ≤ ·)

/-- Stage `A`. -/
noncomputable def machAH : Machine :=
  SchnorrM.machB 0 (pA1 (WH secBits pS pH s hI N) ⨾ pA2 (WH secBits pS pH s hI N) N (lsH pH))
    ElG.coreT (pA3 (pwH pH) (pwP secBits pH) (WH secBits pS pH s hI N) (FH secBits pS pH s hI N))
    (FH secBits pS pH s hI N)

/-- Stage `K`. -/
noncomputable def machKH : Machine :=
  SchnorrM.machB 0 (EtMM.setupKE (WH secBits pS pH s hI N)) ElG.coreT
    (postKH (pwS pS) (WH secBits pS pH s hI N) (FH secBits pS pH s hI N)) (FH secBits pS pH s hI N)

/-- Stage `Z`. -/
noncomputable def machZH : Machine :=
  SchnorrM.machB 0 (setupZH (WH secBits pS pH s hI N) (FH secBits pS pH s hI N)) ElG.coreT
    (postZH (WH secBits pS pH s hI N) (FH secBits pS pH s hI N)) (FH secBits pS pH s hI N)

/-- **The closed handler machine** for the capacity `N`. -/
noncomputable def handM : Machine :=
  (machAH secBits pS pH s hI N).andThenLin
    ((Carry.onFirst (hI.machine CRHash.Alg.hash) (FH secBits pS pH s hI N)).andThenLin
      ((machKH secBits pS pH s hI N).andThenLin
        ((Carry.onFirst (s.machine Signature.Alg.sign) (FH secBits pS pH s hI N)).andThenLin
          (machZH secBits pS pH s hI N))))

end Mach

variable {secBits : ℕ} {pS : Signature.Params} {pH : CRHash.Params} {s : Impl Signature.sig}
  {hI : Impl CRHash.sig}

theorem maxMsg_le_encF : maxMsg pH ≤ (encFinset pH.msgLens).length :=
  Finset.sup_le fun _ h => le_length_encFinset h

theorem mem_lsH (n : ℕ) : n ∈ lsH pH ↔ n ∈ pH.msgLens := Finset.mem_sort _

theorem length_tuple_cons (a : List Bool) (l : List (List Bool)) :
    (encodeTuple (a :: l)).length = 2 * a.length + 1 + (encodeTuple l).length := by
  rw [encodeTuple_cons, List.length_append, Prog.length_frame]

theorem length_encLog_le (st : HSt) : (encLog st.log).length ≤ (encH st).length := by
  unfold encH
  simp only [length_tuple_cons, encodeTuple_nil, encodeTuple_cons, List.length_append,
    Prog.length_frame, List.length_nil]
  omega

/-- The log entries, encoded. -/
def logW (log : List (List Bool × List Bool)) : List (List Bool) :=
  log.map fun e => encodeTuple [e.1, e.2]

theorem encLog_eq (log : List (List Bool × List Bool)) : encLog log = encodeTuple (logW log) := rfl

theorem encodeTuple_snoc (l : List (List Bool)) (x : List Bool) :
    encodeTuple (l ++ [x]) = encodeTuple l ++ MultiTapeTM.frame x := by
  induction l with
  | nil => simp [encodeTuple_cons, encodeTuple_nil]
  | cons a l ih => simp [encodeTuple_cons, ih]

theorem encLog_append (log : List (List Bool × List Bool)) (C h : List Bool) :
    encLog (log ++ [(C, h)]) = encLog log ++ MultiTapeTM.frame (encodeTuple [C, h]) := by
  rw [encLog_eq, encLog_eq, logW, logW, List.map_append]
  exact encodeTuple_snoc _ _

/-- The input of `H`. -/
def hIn (pH : CRHash.Params) (Λ C : List Bool) : List Bool := encodeTuple [pwH pH, Λ, C]

/-! ### Bounds -/

theorem len_C_le {C : List Bool} (hC : C.length ≤ maxMsg pH + 1) :
    C.length + 4 ≤ Nb secBits pS pH s hI := by
  have := maxMsg_le_encF (pH := pH)
  have hN := Nb_def (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  omega

theorem len_entry_lt {N : ℕ} {st : HSt} (hs : GoodH pH s hI N st) :
    ∀ w ∈ logW st.log, w.length < Nb secBits pS pH s hI := by
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  obtain ⟨hm, hh⟩ := hs.2.1 e he
  have h1 := length_le_maxMsg hm
  have h2 : e.2.length ≤ hashCap hI := by rw [hh]; exact length_hashFn_le _ _
  have := maxMsg_le_encF (pH := pH)
  have hN := Nb_def (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  rw [ElG.len_tuple2]
  unfold hashCap at h2
  omega

theorem len_encH_parts (st : HSt) :
    st.lam.length + st.pk.length + st.sk.length + (encLog st.log).length ≤ (encH st).length := by
  unfold encH
  simp only [length_tuple_cons, encodeTuple_nil, List.length_nil]
  omega

/-! ### Stage `A` -/

theorem run_machAH (N : ℕ) (C : List Bool) (st : HSt) (hC : C.length ≤ maxMsg pH + 1)
    (hs : GoodH pH s hI N st) :
    (machAH secBits pS pH s hI N).run (encodeTuple [C, encH st]) =
      PMF.pure (outA (pwH pH) (pwP secBits pH) C st.fl st.lam st.pk st.sk (encLog st.log)
        (st.fl && decide (C.length ∈ lsH pH))
        (st.fl && decide (C.length ∈ lsH pH) && !decide (st.log.length = N))) := by
  have hE := length_encH_le N st hs
  have hent := len_entry_lt (secBits := secBits) (pS := pS) hs
  obtain ⟨hl, -, hΛ, hpk, hsk⟩ := hs
  have hCN := len_C_le (secBits := secBits) (pS := pS) (s := s) (hI := hI) hC
  have hp := len_encH_parts st
  have hN := Nb_def (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  unfold lamCap at hΛ; unfold keyCap at hpk hsk
  set W := WH secBits pS pH s hI N with hW
  set F := FH secBits pS pH s hI N with hF
  have hWd : W = Nb secBits pS pH s hI + EH pH s hI N + 2 := rfl
  have hFd : F = 16 * W := rfl
  rw [machAH, run_machB_zero (shapeA _ _ _ _ _ _) _ _ (by
    rw [ElG.len_tuple2]; omega)]
  congr 1
  rw [run_seq, encH, run_pA1 W C [st.fl] st.lam st.pk st.sk (encLog st.log) (by omega) (by
      unfold encH at hE; omega),
    encLog_eq, run_pA2 W N (lsH pH) C st.fl st.lam st.pk st.sk (logW st.log) (by omega)
      (by simp [logW]; exact hl) (fun w hw => (hent w hw).trans_le (by omega)),
    ElG.coreT, run_nop]
  have hlw : (logW st.log).length = st.log.length := by simp [logW]
  rw [run_pA3 (pwH pH) (pwP secBits pH) W F C st.fl st.lam st.pk st.sk _ N _ _ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by rw [← encLog_eq]; omega)
    (by rw [ElG.len_tuple3]; omega) (by rw [ElG.len_tuple2, ElG.len_tuple2]; omega)
    (by rw [ElG.len_tuple2]; omega) (by simp only [length_tuple_cons, encodeTuple_nil,
      List.length_nil, List.length_singleton]; omega)]
  simp only [hlw, ← encLog_eq]

/-! ### Stages `K`, `⟨S⟩`, `Z` -/

theorem run_tailH (N : ℕ) (wH sk C a0 P L : List Bool) (bm ba : Bool)
    (hwH : wH.length ≤ hashCap hI) (hsk : sk.length ≤ keyCap s) (hC : C.length ≤ maxMsg pH + 1)
    (ha : a0.length ≤ 2 * Nb secBits pS pH s hI) (hP : P.length ≤ EH pH s hI N)
    (hL : L.length ≤ EH pH s hI N) :
    ((machKH secBits pS pH s hI N).andThenLin
        ((Carry.onFirst (s.machine Signature.Alg.sign) (FH secBits pS pH s hI N)).andThenLin
          (machZH secBits pS pH s hI N))).run
        (MultiTapeTM.frame wH ++ (MultiTapeTM.frame sk ++
          encodeTuple [C, a0, P, L, flW bm, flW ba])) =
      ((s.machine Signature.Alg.sign).run
          (encodeTuple [pwS pS, sk, StreamCipher.dec1 wH])).bind fun wS =>
        PMF.pure (outZ wS (StreamCipher.dec1 wH) C a0 P L bm ba) := by
  have hN := Nb_def (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hm := maxMsg_le_encF (pH := pH)
  have hdl := length_dec1_le wH
  have f1 := length_flW bm
  have f2 := length_flW ba
  unfold hashCap at hwH; unfold keyCap at hsk
  set W := WH secBits pS pH s hI N with hW
  set F := FH secBits pS pH s hI N with hF
  have hWd : W = Nb secBits pS pH s hI + EH pH s hI N + 2 := rfl
  have hFd : F = 16 * W := rfl
  have hpw : (pwS pS).length + 4 ≤ Nb secBits pS pH s hI := by omega
  set R := encodeTuple [C, a0, P, L, flW bm, flW ba] with hR
  have hRl : R.length = 2 * C.length + 2 * a0.length + 2 * P.length + 2 * L.length +
      2 * (flW bm).length + 2 * (flW ba).length + 6 := by
    simp only [hR, length_tuple_cons, encodeTuple_nil, List.length_nil]; omega
  rw [Machine.run_andThenLin, machKH, run_machB_zero (shapeKH _ _ _) _ _ (by
      simp only [List.length_append, Prog.length_frame]; omega), ← List.append_assoc,
    out_KH (pwS pS) wH sk R [] W F (by omega) (by omega) (by rw [ElG.len_tuple3]; omega)
      (by omega), PMF.pure_bind, Machine.run_andThenLin, List.append_assoc,
    Carry.run_onFirst _ F _ _ (by
      simp only [List.length_append, Prog.length_frame, ElG.len_tuple3]; omega), PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro wS hwS
  have hsl := length_le_time_of_mem _ _ _ hwS
  simp only [Function.comp_apply]
  have hin : MultiTapeTM.frame wS ++ (MultiTapeTM.frame (StreamCipher.dec1 wH) ++ R) =
      MultiTapeTM.frame wS ++ encodeTuple [StreamCipher.dec1 wH, C, a0, P, L, flW bm, flW ba] := by
    rw [hR, encodeTuple_cons (StreamCipher.dec1 wH)]
  rw [hin, machZH, run_machB_zero (shapeZH _ _) _ _ (by
      simp only [List.length_append, Prog.length_frame, length_tuple_cons, encodeTuple_nil,
        List.length_nil]; omega),
    out_ZH wS _ C a0 P L [] bm ba W F (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [ElG.len_tuple2]; omega) (by omega) (by rw [ElG.len_tuple2]; omega) (by omega)]

/-! ### The law -/

theorem encH_true (st : HSt) (log : List (List Bool × List Bool)) :
    encH { st with fl := true, log := log } =
      encodeTuple [[true], st.lam, st.pk, st.sk] ++ MultiTapeTM.frame (encLog log) := by
  rw [encH, show [[true], st.lam, st.pk, st.sk, encLog log] =
    [[true], st.lam, st.pk, st.sk] ++ [encLog log] from rfl, encodeTuple_snoc]

/-- **The law of the closed handler machine**: `hF (some N)` on `encodeTuple [C, encH st]`. -/
theorem run_handM (N : ℕ) (C : List Bool) (st : HSt) (hC : C.length ≤ maxMsg pH + 1)
    (hs : GoodH pH s hI N st) :
    (handM secBits pS pH s hI N).run (encodeTuple [C, encH st]) =
      (hF secBits pS pH s hI (some N) C st).map fun y => encodeTuple [y.1, encH y.2] := by
  have hE := length_encH_le N st hs
  have hp := len_encH_parts st
  have hN := Nb_def (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hm := maxMsg_le_encF (pH := pH)
  obtain ⟨hl, hlog, hΛ, hpk, hsk⟩ := hs
  set bm := st.fl && decide (C.length ∈ lsH pH) with hbm
  set ba := st.fl && decide (C.length ∈ lsH pH) && !decide (st.log.length = N) with hba
  set a0 := ans0 (pwP secBits pH) st.fl st.lam st.pk with ha0
  set P := encodeTuple [[true], st.lam, st.pk, st.sk] with hP
  have ha0l : a0.length ≤ 2 * Nb secBits pS pH s hI := by
    rw [ha0, ans0]; split_ifs
    · simp
    · rw [ElG.len_tuple2, ElG.len_tuple2]; unfold lamCap at hΛ; unfold keyCap at hpk; omega
  have hPl : P.length ≤ EH pH s hI N := by
    have : P.length + 2 * (encLog st.log).length + 1 = (encH st).length := by
      simp only [hP, encH, length_tuple_cons, encodeTuple_nil, List.length_nil,
        List.length_singleton]; omega
    omega
  rw [handM, Machine.run_andThenLin, run_machAH N C st hC ⟨hl, hlog, hΛ, hpk, hsk⟩, PMF.pure_bind]
  have hout : outA (pwH pH) (pwP secBits pH) C st.fl st.lam st.pk st.sk (encLog st.log) bm ba =
      MultiTapeTM.frame (hIn pH st.lam C) ++ (MultiTapeTM.frame st.sk ++
        encodeTuple [C, a0, P, encLog st.log, flW bm, flW ba]) := by
    simp only [outA, hIn, encodeTuple_cons (encodeTuple [pwH pH, st.lam, C]),
      encodeTuple_cons st.sk, ha0, hP]
  rw [hout, Machine.run_andThenLin, Carry.run_onFirst _ _ _ _ (by
      simp only [List.length_append, Prog.length_frame, hIn, ElG.len_tuple3, length_tuple_cons,
        encodeTuple_nil, List.length_nil]
      have := length_flW bm; have := length_flW ba
      have : (FH secBits pS pH s hI N) = 16 * (Nb secBits pS pH s hI + EH pH s hI N + 2) := rfl
      unfold lamCap at hΛ; unfold keyCap at hsk
      omega), PMF.bind_map]
  have htail : ∀ wH ∈ ((hI.machine CRHash.Alg.hash).run (hIn pH st.lam C)).support,
      (((machKH secBits pS pH s hI N).andThenLin
        ((Carry.onFirst (s.machine Signature.Alg.sign) (FH secBits pS pH s hI N)).andThenLin
          (machZH secBits pS pH s hI N))).run ∘ fun w => MultiTapeTM.frame w ++
            (MultiTapeTM.frame st.sk ++ encodeTuple [C, a0, P, encLog st.log, flW bm, flW ba])) wH =
      ((s.machine Signature.Alg.sign).run
          (encodeTuple [pwS pS, st.sk, HashSign.hashFn pH hI st.lam C])).bind fun wS =>
        PMF.pure (outZ wS (HashSign.hashFn pH hI st.lam C) C a0 P (encLog st.log) bm ba) := by
    intro wH hwH
    have hdec : StreamCipher.dec1 wH = HashSign.hashFn pH hI st.lam C := by
      have h1 := HashSign.hash_eq pH hI st.lam C
      rw [CRHash.hash, Glue.out1_eq_map _ _ (by decide)] at h1
      have h2 : StreamCipher.dec1 wH ∈ (PMF.pure (HashSign.hashFn pH hI st.lam C)).support := by
        rw [← h1]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨wH, hwH, rfl⟩
      simpa using h2
    have hwl := length_le_time_of_mem _ _ _ hwH
    simp only [Function.comp_apply]
    rw [run_tailH N wH st.sk C a0 P (encLog st.log) bm ba hwl hsk hC ha0l hPl
      (by have := length_encLog_le st; omega), hdec]
  rw [Probability.PMF.bind_congr_on_support _ _ _ htail, PMF.bind_const]
  -- the cases of the handler
  have hmem : C.length ∈ lsH pH ↔ CRHash.IsMsg pH C := by rw [mem_lsH]; rfl
  unfold hF
  cases hfl : st.fl
  · -- the input of the adversary
    have e1 : bm = false := by rw [hbm, hfl]; rfl
    have e2 : ba = false := by rw [hba, hfl]; rfl
    simp only [Bool.false_eq_true, if_false, PMF.pure_map]
    rw [e1, e2]
    simp only [outZ, Bool.false_eq_true, if_false, PMF.bind_const]
    congr 1
    rw [encodeTuple_cons, encodeTuple_cons, encodeTuple_nil, List.append_nil]
    congr 1
    · rw [ha0, ans0, hfl]; rfl
    · rw [hP, ← encH_true st st.log]
  · by_cases hc : CRHash.IsMsg pH C
    · -- a message: sign and log
      have e1 : bm = true := by rw [hbm, hfl]; simp [hmem.mpr hc]
      have e2 : ba = !decide (st.log.length = N) := by rw [hba, hfl]; simp [hmem.mpr hc]
      simp only [if_true, if_pos hc, PMF.map_comp]
      rw [Signature.sign, Glue.out1_eq_map _ _ (by decide), PMF.map_comp, ← PMF.bind_pure_comp]
      congr 1
      funext wS
      simp only [Function.comp_apply, e1, outZ, if_true]
      congr 1
      rw [encodeTuple_cons, encodeTuple_cons, encodeTuple_nil, List.append_nil]
      congr 1
      simp only [Option.all_some]
      rw [encH_true st]
      rw [e2]
      by_cases hn : st.log.length = N
      · simp [hn, hP]
      · have hlt : st.log.length < N := lt_of_le_of_ne hl hn
        simp [hn, hlt, encLog_append, hP, encodeTuple_cons, encodeTuple_nil]
    · -- not a message: the empty answer
      have e1 : bm = false := by rw [hbm, hfl]; simp [hmem, hc]
      have e2 : ba = false := by rw [hba, hfl]; simp [hmem, hc]
      simp only [if_true, if_neg hc, PMF.pure_map]
      rw [e1, e2]
      simp only [outZ, Bool.false_eq_true, if_false, PMF.bind_const]
      congr 1
      rw [encodeTuple_cons, encodeTuple_cons, encodeTuple_nil, List.append_nil]
      congr 1
      · rw [ha0, ans0, hfl]; rfl
      · rw [hP]
        have : st = { st with fl := true, log := st.log } := by cases st; simp_all
        conv_rhs => rw [this]
        rw [encH_true st st.log]

end Foundations.HashSignHH
