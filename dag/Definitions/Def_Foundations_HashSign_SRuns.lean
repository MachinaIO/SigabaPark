import Definitions.Def_Foundations_HashSign_SOracle

/-!
# Hash-and-sign (Theorem 13.1): the routines of `B_S` realize their joint oracle

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). For good parameters (`SPar.Good`), each of the
five routines `HfS sp o` (`Def_Foundations_HashSign_SOracle`) realizes the joint oracle `ojS` on
the encoded handler states `encS (Λ, pk)` with `|Λ|, |pk| ≤ N` (`fwdRuns_HfS`), through the generic
law `fwdRuns_gR` (`Def_Foundations_HashSign_SRoutine`) and the program semantics of
`Def_Foundations_HashSign_SProgs`/`SProgs2` (`law_ch0` … `law_ch4`). `ojS_inv`: the joint oracle
keeps the bounds of the states and answers with at most `10 N + 10` bits.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

theorem len_enc2 (a c : List Bool) : (encodeTuple [a, c]).length = 2 * a.length + 2 * c.length + 2 := by
  rw [encodeTuple_two, List.length_append, MultiTapeTM.length_frame, MultiTapeTM.length_frame]
  ring

theorem len_enc3 (a c d : List Bool) :
    (encodeTuple [a, c, d]).length = 2 * a.length + 2 * c.length + 2 * d.length + 3 := by
  rw [encodeTuple_three, List.length_append, List.length_append, MultiTapeTM.length_frame,
    MultiTapeTM.length_frame, MultiTapeTM.length_frame]
  ring

section Ch

variable (sp : SPar) (hg : sp.Good)

/-- The good pairs: states `encodeTuple [Λ, pk]` with `|Λ|, |pk| ≤ N`. -/
def GdS (N : ℕ) (_b st : List Bool) : Prop :=
  ∃ Λ pk, st = encodeTuple [Λ, pk] ∧ Λ.length ≤ N ∧ pk.length ≤ N

theorem st_leS {N : ℕ} {b st : List Bool} (h : GdS N b st) : st.length ≤ 4 * N + 2 := by
  obtain ⟨Λ, pk, rfl, h1, h2⟩ := h
  rw [len_enc2]; omega

theorem len_flagW (x : Bool) : (EtMM.flagW x).length ≤ 1 := by
  unfold EtMM.flagW; split_ifs <;> simp

theorem take_le (L : ℕ) (b : List Bool) : (b.take (L + 1)).length ≤ L + 1 :=
  List.length_take_le _ _

include hg in
theorem hB_S (M : Machine) (hM : M.time ≤ sp.N) : sp.L + 1 + sp.N + M.time ≤ sp.B := by
  have := hg.hL; unfold SPar.B; omega

/-! ### Channel 0 -/

include hg in
theorem ghyp0 : GHyp sp.H sp.L sp.N sp.B sp.N (P1s sp.pwH sp.Ls sp.N) (P2s sp.N sp.N) P3s
    (GdS sp.N) where
  lf1 := lf_P1s _ _ _
  cf1 := cf_P1s _ _ _
  lf2 := lf_P2s _ _
  cf2 := cf_P2s _ _
  lf3 := lf_P3s
  cf3 := cf_P3s
  hB := hB_S sp hg sp.H hg.hH
  st_le := fun b st h => (st_leS h).trans (by unfold SPar.B; omega)
  fit1 := by
    rintro b st ⟨Λ, pk, rfl, hΛ, hpk⟩
    have hL := hg.hL
    simp only [v1]
    rw [run_P1s _ _ _ _ _ _ _ hΛ (by omega)]
    refine ⟨fun i => ?_, by simp [vS]⟩
    have h1 := len_enc2 Λ pk
    have h2 := len_enc3 sp.pwH Λ (b.take (sp.L + 1))
    have h3 := take_le sp.L b
    have h4 := hg.hwH
    have h5 := len_flagW (decide ((b.take (sp.L + 1)).length ∈ sp.Ls))
    simp only [vS, Function.update_apply, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil]) <;> omega
  fit3 := by
    rintro b st ⟨Λ, pk, rfl, hΛ, hpk⟩ W hW
    have hL := hg.hL
    have hWl : W.length ≤ sp.N := (length_le_time_of_mem _ _ W hW).trans hg.hH
    simp only [v3, v1] at hW ⊢
    rw [run_P1s _ _ _ _ _ _ _ hΛ (by omega)] at hW ⊢
    rw [run_P2s _ _ _ _ _ _ hWl]
    have h1 := len_enc2 Λ pk
    have hd := (length_dec1_le W).trans hWl
    split_ifs with hfl
    · refine ⟨fun i => ?_, by simp [vQ], by simp [vQ], fun _ => ⟨StreamCipher.dec1 W, ?_, hd⟩⟩
      · simp only [vQ, Function.update_apply, ℓB, SPar.B]
        split_ifs <;> (try simp only [List.length_nil, List.length_append,
          MultiTapeTM.length_frame, List.length_replicate, List.length_cons]) <;> omega
      · simp [vQ]
    · refine ⟨fun i => ?_, by simp [lv], by simp [lv], fun h => absurd (by simp [lv]) h⟩
      simp only [lv, ℓB, SPar.B]
      split_ifs <;> (try simp only [List.length_nil]) <;> omega

include hg in
/-- **Channel 0**: the law of the signing routine. -/
theorem law_ch0 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (b Λ pk : List Bool) (hΛ : Λ.length ≤ sp.N) (u : τ) :
    gLaw sp.Mc sp.H sp.L sp.N (P1s sp.pwH sp.Ls sp.N) (P2s sp.N sp.N) P3s O' b
        (encodeTuple [Λ, pk]) u =
      (ojS sp O' (0, b) ((Λ, pk), u)).map
        fun r => (Inline.layout b r.1 (encS r.2.1), r.2.2) := by
  have hL := hg.hL
  unfold gLaw ojS
  simp only [v3, v1]
  have e0 : ((0 : Fin 5), b).1 = 0 := rfl
  rw [run_P1s _ _ _ _ _ _ _ hΛ (by omega)]
  simp only [e0, ↓reduceIte]
  have h40 : vS (encodeTuple [Λ, pk]) (EtMM.flagW (decide ((b.take (sp.L + 1)).length ∈ sp.Ls)))
      (encodeTuple [sp.pwH, Λ, b.take (sp.L + 1)]) 40 =
      encodeTuple [sp.pwH, Λ, b.take (sp.L + 1)] := by simp [vS]
  rw [h40]
  set fl := decide ((b.take (sp.L + 1)).length ∈ sp.Ls) with hfl
  set vv := vS (encodeTuple [Λ, pk]) (EtMM.flagW fl) (encodeTuple [sp.pwH, Λ, b.take (sp.L + 1)])
    with hvv
  have hsupp : ∀ W ∈ (sp.H.run (encodeTuple [sp.pwH, Λ, b.take (sp.L + 1)])).support,
      W.length ≤ sp.N := fun W hW => (length_le_time_of_mem _ _ W hW).trans hg.hH
  by_cases hm : (b.take (sp.L + 1)).length ∈ sp.Ls
  · rw [if_pos hm, PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro W hW
    have hv3 : run (P2s sp.N sp.N) (Function.update vv 41 W) = vQ (encodeTuple [Λ, pk])
        (MultiTapeTM.frame (StreamCipher.dec1 W) ++ List.replicate sp.N true) := by
      have hflt : fl = true := by rw [hfl]; exact decide_eq_true hm
      rw [hvv, run_P2s _ _ _ _ _ _ (hsupp W hW), hflt]
      exact if_pos rfl
    rw [hv3, if_neg (by simp [vQ]), PMF.map_comp]
    have hq : MultiTapeTM.unframe (vQ (encodeTuple [Λ, pk])
        (MultiTapeTM.frame (StreamCipher.dec1 W) ++ List.replicate sp.N true) 36) =
        StreamCipher.dec1 W := by simp [vQ]
    rw [hq]
    congr 1
    funext r
    simp only [Function.comp_apply]
    rw [run_P3s, layout_G]
    rfl
  · rw [if_neg hm, PMF.pure_map, layout_G]
    rw [Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (G sp.Mc b (lv [] (encodeTuple [Λ, pk])), u)) (fun W hW => by
        have hv3 : run (P2s sp.N sp.N) (Function.update vv 41 W) = lv [] (encodeTuple [Λ, pk]) := by
          have hflf : fl = false := by rw [hfl]; exact decide_eq_false hm
          rw [hvv, run_P2s _ _ _ _ _ _ (hsupp W hW), hflf]
          exact if_neg (by simp)
        rw [hv3, if_pos (by simp [lv])]), PMF.bind_const]
    rfl

/-! ### Channel 1 -/

include hg in
theorem ghyp1 : GHyp sp.H sp.L sp.N sp.B sp.N (P1f sp.pwP (4 * sp.N + 2)) P12 P12 (GdS sp.N) where
  lf1 := lf_P1f _ _
  cf1 := cf_P1f _ _
  lf2 := lf_P12
  cf2 := cf_P12
  lf3 := lf_P12
  cf3 := cf_P12
  hB := hB_S sp hg sp.H hg.hH
  st_le := fun b st h => (st_leS h).trans (by unfold SPar.B; omega)
  fit1 := by
    intro b st h
    have h1 := st_leS h
    have h2 := hg.hwP
    simp only [v1]
    rw [run_P1f _ _ _ _ _ h1]
    refine ⟨fun i => ?_, by simp [lv]⟩
    simp only [lv, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil, List.length_append, MultiTapeTM.length_frame])
      <;> omega
  fit3 := by
    intro b st h W _
    have h1 := st_leS h
    have h2 := hg.hwP
    simp only [v3, v1]
    rw [run_P1f _ _ _ _ _ h1, run_P12]
    refine ⟨fun i => ?_, by simp [lv], by simp [lv], fun h' => absurd (by simp [lv]) h'⟩
    simp only [lv, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil, List.length_append, MultiTapeTM.length_frame])
      <;> omega

include hg in
theorem law_ch1 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (b Λ pk : List Bool) (hΛ : Λ.length ≤ sp.N) (hpk : pk.length ≤ sp.N) (u : τ) :
    gLaw sp.Mc sp.H sp.L sp.N (P1f sp.pwP (4 * sp.N + 2)) P12 P12 O' b (encodeTuple [Λ, pk]) u =
      (ojS sp O' (1, b) ((Λ, pk), u)).map
        fun r => (Inline.layout b r.1 (encS r.2.1), r.2.2) := by
  have h1 : (encodeTuple [Λ, pk]).length ≤ 4 * sp.N + 2 := st_leS (b := b) ⟨Λ, pk, rfl, hΛ, hpk⟩
  have h2 := hg.hwP
  unfold gLaw ojS
  simp only [v3, v1]
  rw [run_P1f _ _ _ _ _ h1]
  simp only [run_P12]
  rw [if_pos (by simp [lv]), PMF.bind_const]
  have e1 : ((1 : Fin 5), b).1 = 1 := rfl
  simp only [e1, show ((1 : Fin 5) = 0) = False from by decide, ↓reduceIte, PMF.pure_map]
  rw [List.take_of_length_le (by
    simp only [encS, List.length_append, MultiTapeTM.length_frame, SPar.Lf]; omega), layout_G]
  rfl

/-! ### Channel 2 -/

include hg in
theorem ghyp2 : GHyp sp.H sp.L sp.N sp.B sp.N P0 P0 P0 (GdS sp.N) where
  lf1 := lf_P0
  cf1 := cf_P0
  lf2 := lf_P0
  cf2 := cf_P0
  lf3 := lf_P0
  cf3 := cf_P0
  hB := hB_S sp hg sp.H hg.hH
  st_le := fun b st h => (st_leS h).trans (by unfold SPar.B; omega)
  fit1 := by
    intro b st h
    have h1 := st_leS h
    simp only [v1]
    rw [run_P0_v0]
    refine ⟨fun i => ?_, by simp [lv]⟩
    simp only [lv, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil]) <;> omega
  fit3 := by
    intro b st h W _
    have h1 := st_leS h
    simp only [v3, v1]
    rw [run_P0_v0, run_P0_lv]
    refine ⟨fun i => ?_, by simp [lv], by simp [lv], fun h' => absurd (by simp [lv]) h'⟩
    simp only [lv, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil]) <;> omega

theorem law_ch2 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (b Λ pk : List Bool) (u : τ) :
    gLaw sp.Mc sp.H sp.L sp.N P0 P0 P0 O' b (encodeTuple [Λ, pk]) u =
      (ojS sp O' (2, b) ((Λ, pk), u)).map
        fun r => (Inline.layout b r.1 (encS r.2.1), r.2.2) := by
  unfold gLaw ojS
  simp only [v3, v1]
  rw [run_P0_v0]
  simp only [run_P0_lv]
  rw [if_pos (by simp [lv]), PMF.bind_const]
  have e1 : ((2 : Fin 5), b).1 = 2 := rfl
  simp only [e1, show ((2 : Fin 5) = 0) = False from by decide,
    show ((2 : Fin 5) = 1) = False from by decide, ↓reduceIte, PMF.pure_map]
  rw [layout_G]
  rfl

/-! ### Channel 3 -/

include hg in
theorem ghyp3 : GHyp sp.H sp.L sp.N sp.B sp.N (P1o sp.pwH sp.N) (P2o sp.N) P12 (GdS sp.N) where
  lf1 := lf_P1o _ _
  cf1 := cf_P1o _ _
  lf2 := lf_P2o _
  cf2 := cf_P2o _
  lf3 := lf_P12
  cf3 := cf_P12
  hB := hB_S sp hg sp.H hg.hH
  st_le := fun b st h => (st_leS h).trans (by unfold SPar.B; omega)
  fit1 := by
    rintro b st ⟨Λ, pk, rfl, hΛ, hpk⟩
    have h1 := len_enc2 Λ pk
    have h2 := len_enc3 sp.pwH Λ (mF sp.pwH sp.L sp.N b (encodeTuple [Λ, pk]))
    have h3 := mF_le sp.pwH sp.L sp.N b Λ pk hΛ
    have h4 := rF_le sp.pwH sp.L sp.N b Λ pk hΛ
    have h5 := hg.hwH
    have hL := hg.hL
    simp only [v1]
    rw [run_P1o _ _ _ _ _ _ hΛ]
    refine ⟨fun i => ?_, by simp [vO]⟩
    simp only [vO, Function.update_apply, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil]) <;> omega
  fit3 := by
    rintro b st ⟨Λ, pk, rfl, hΛ, hpk⟩ W hW
    have h1 := len_enc2 Λ pk
    have h4 := rF_le sp.pwH sp.L sp.N b Λ pk hΛ
    have hL := hg.hL
    have hWl : W.length ≤ sp.N := (length_le_time_of_mem _ _ W hW).trans hg.hH
    have hd := (length_dec1_le W).trans hWl
    simp only [v3, v1]
    rw [run_P1o _ _ _ _ _ _ hΛ, run_P2o _ _ _ _ _ hWl (by omega)]
    refine ⟨fun i => ?_, by simp [lv], by simp [lv], fun h' => absurd (by simp [lv]) h'⟩
    simp only [lv, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil, List.length_append, MultiTapeTM.length_frame])
      <;> omega

include hg in
theorem law_ch3 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (b Λ pk : List Bool) (hΛ : Λ.length ≤ sp.N) (u : τ) :
    gLaw sp.Mc sp.H sp.L sp.N (P1o sp.pwH sp.N) (P2o sp.N) P12 O' b (encodeTuple [Λ, pk]) u =
      (ojS sp O' (3, b) ((Λ, pk), u)).map
        fun r => (Inline.layout b r.1 (encS r.2.1), r.2.2) := by
  have h4 := rF_le sp.pwH sp.L sp.N b Λ pk hΛ
  have hL := hg.hL
  unfold gLaw ojS
  simp only [v3, v1]
  rw [run_P1o _ _ _ _ _ _ hΛ]
  have e1 : ((3 : Fin 5), b).1 = 3 := rfl
  simp only [e1, show ((3 : Fin 5) = 0) = False from by decide,
    show ((3 : Fin 5) = 1) = False from by decide, show ((3 : Fin 5) = 2) = False from by decide,
    ↓reduceIte, PMF.map_comp]
  have h40 : vO (encodeTuple [Λ, pk]) (rF sp.pwH sp.L sp.N b (encodeTuple [Λ, pk]))
      (encodeTuple [sp.pwH, Λ, mF sp.pwH sp.L sp.N b (encodeTuple [Λ, pk])]) 40 =
      encodeTuple [sp.pwH, Λ, mF sp.pwH sp.L sp.N b (encodeTuple [Λ, pk])] := by simp [vO]
  rw [h40, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro W hW
  have hWl : W.length ≤ sp.N := (length_le_time_of_mem _ _ W hW).trans hg.hH
  have hd := (length_dec1_le W).trans hWl
  rw [run_P2o _ _ _ _ _ hWl (by omega), if_pos (by simp [lv])]
  simp only [Function.comp_apply]
  rw [layout_G, List.take_of_length_le (by
    simp only [List.length_append, MultiTapeTM.length_frame, SPar.La, encS]; omega)]
  rfl

/-! ### Channel 4 -/

include hg in
theorem ghyp4 : GHyp sp.P sp.L sp.N sp.B sp.N (P1i sp.pwH sp.N) (P2i sp.N) P12 (GdS sp.N) where
  lf1 := lf_P1i _ _
  cf1 := cf_P1i _ _
  lf2 := lf_P2i _
  cf2 := cf_P2i _
  lf3 := lf_P12
  cf3 := cf_P12
  hB := hB_S sp hg sp.P hg.hP
  st_le := fun b st h => (st_leS h).trans (by unfold SPar.B; omega)
  fit1 := by
    intro b st _
    have h3 := pkF_le sp.L sp.N b st
    have h5 := hg.hwH
    simp only [v1]
    rw [run_P1i]
    refine ⟨fun i => ?_, by simp [vI]⟩
    simp only [vI, Function.update_apply, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil, MultiTapeTM.length_frame]) <;> omega
  fit3 := by
    intro b st _ W hW
    have h3 := pkF_le sp.L sp.N b st
    simp only [v1] at hW
    rw [run_P1i] at hW
    have hWl : W.length ≤ sp.N := (length_le_time_of_mem _ _ W hW).trans hg.hP
    have hd := (length_dec1_le W).trans hWl
    have h1 := len_enc2 (StreamCipher.dec1 W) (pkF sp.L sp.N b st)
    simp only [v3, v1]
    rw [run_P1i, run_P2i _ _ _ _ hWl h3]
    refine ⟨fun i => ?_, by simp [lv], by simp [lv], fun h' => absurd (by simp [lv]) h'⟩
    simp only [lv, ℓB, SPar.B]
    split_ifs <;> (try simp only [List.length_nil]) <;> omega

include hg in
theorem law_ch4 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (b Λ pk : List Bool) (u : τ) :
    gLaw sp.Mc sp.P sp.L sp.N (P1i sp.pwH sp.N) (P2i sp.N) P12 O' b (encodeTuple [Λ, pk]) u =
      (ojS sp O' (4, b) ((Λ, pk), u)).map
        fun r => (Inline.layout b r.1 (encS r.2.1), r.2.2) := by
  have h3 := pkF_le sp.L sp.N b (encodeTuple [Λ, pk])
  unfold gLaw ojS
  simp only [v3, v1]
  rw [run_P1i]
  have e1 : ((4 : Fin 5), b).1 = 4 := rfl
  simp only [e1, show ((4 : Fin 5) = 0) = False from by decide,
    show ((4 : Fin 5) = 1) = False from by decide, show ((4 : Fin 5) = 2) = False from by decide,
    show ((4 : Fin 5) = 3) = False from by decide, ↓reduceIte, PMF.map_comp]
  have h40 : vI sp.pwH (pkF sp.L sp.N b (encodeTuple [Λ, pk])) 40 =
      MultiTapeTM.frame sp.pwH := by simp [vI]
  rw [h40, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro W hW
  have hWl : W.length ≤ sp.N := (length_le_time_of_mem _ _ W hW).trans hg.hP
  rw [run_P2i _ _ _ _ hWl h3, if_pos (by simp [lv])]
  simp only [Function.comp_apply]
  rw [layout_G]
  rfl

/-! ### All channels -/

theorem layout_eq (b a w : List Bool) :
    Inline.layout (m := 42 + mTapes sp.Mc) b a w = G sp.Mc b (lv a w) := layout_G b a w

include hg in
/-- **The routines realize the joint oracle.** -/
theorem fwdRuns_HfS {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (o : Fin 5)
    (b : List Bool) (s : List Bool × List Bool) (hs : InvS sp.N s) :
    Relay.FwdRuns O' (HfS sp o) (Inline.layout b [] (encS s))
      (fun t => (ojS sp O' (o, b) (s, t)).map
        fun r => (Inline.layout b r.1 (encS r.2.1), r.2.2)) := by
  obtain ⟨Λ, pk⟩ := s
  obtain ⟨hΛ, hpk⟩ := hs
  have hgd : GdS sp.N b (encodeTuple [Λ, pk]) := ⟨Λ, pk, rfl, hΛ, hpk⟩
  rw [layout_eq]
  fin_cases o
  · have h := fwdRuns_gR (Mc := sp.Mc) (h := sp.hHt) O' (ghyp0 sp hg) b (encodeTuple [Λ, pk]) hgd
    rw [funext fun u => law_ch0 sp hg O' b Λ pk hΛ u] at h
    exact h
  · have h := fwdRuns_gR (Mc := sp.Mc) (h := sp.hHt) O' (ghyp1 sp hg) b (encodeTuple [Λ, pk]) hgd
    rw [funext fun u => law_ch1 sp hg O' b Λ pk hΛ hpk u] at h
    exact h
  · have h := fwdRuns_gR (Mc := sp.Mc) (h := sp.hHt) O' (ghyp2 sp hg) b (encodeTuple [Λ, pk]) hgd
    rw [funext fun u => law_ch2 sp O' b Λ pk u] at h
    exact h
  · have h := fwdRuns_gR (Mc := sp.Mc) (h := sp.hHt) O' (ghyp3 sp hg) b (encodeTuple [Λ, pk]) hgd
    rw [funext fun u => law_ch3 sp hg O' b Λ pk hΛ u] at h
    exact h
  · have h := fwdRuns_gR (Mc := sp.Mc) (h := sp.hPt) O' (ghyp4 sp hg) b (encodeTuple [Λ, pk]) hgd
    rw [funext fun u => law_ch4 sp hg O' b Λ pk u] at h
    exact h

include hg in
/-- **The joint oracle keeps the states and answers with at most `10 N + 10` bits.** -/
theorem ojS_inv {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (o : Fin 5)
    (b : List Bool) (s : List Bool × List Bool) (t : τ) (hs : InvS sp.N s) :
    ∀ r ∈ (ojS sp O' (o, b) (s, t)).support, InvS sp.N r.2.1 ∧ r.1.length ≤ sp.La := by
  intro r hr
  have hL := hg.hL
  unfold ojS at hr
  fin_cases o
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at hr
    split_ifs at hr
    · rw [PMF.mem_support_bind_iff] at hr
      obtain ⟨W, -, hr⟩ := hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨r', -, rfl⟩ := hr
      exact ⟨hs, (List.length_take_le _ _).trans (by unfold SPar.La; omega)⟩
    · rw [PMF.mem_support_pure_iff] at hr
      subst hr
      exact ⟨hs, by simp⟩
  · simp only [Fin.mk_one, Fin.isValue, show ((1 : Fin 5) = 0) = False from by decide,
      ↓reduceIte, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨hs, (List.length_take_le _ _).trans (by unfold SPar.La SPar.Lf; omega)⟩
  · simp only [Fin.reduceFinMk, Fin.isValue, show ((2 : Fin 5) = 0) = False from by decide,
      show ((2 : Fin 5) = 1) = False from by decide, ↓reduceIte, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨hs, by simp⟩
  · simp only [Fin.reduceFinMk, Fin.isValue, show ((3 : Fin 5) = 0) = False from by decide,
      show ((3 : Fin 5) = 1) = False from by decide, show ((3 : Fin 5) = 2) = False from by decide,
      ↓reduceIte, PMF.mem_support_map_iff] at hr
    obtain ⟨W, -, rfl⟩ := hr
    exact ⟨hs, List.length_take_le _ _⟩
  · simp only [Fin.reduceFinMk, Fin.isValue, show ((4 : Fin 5) = 0) = False from by decide,
      show ((4 : Fin 5) = 1) = False from by decide, show ((4 : Fin 5) = 2) = False from by decide,
      show ((4 : Fin 5) = 3) = False from by decide, ↓reduceIte, PMF.mem_support_map_iff] at hr
    obtain ⟨W, hW, rfl⟩ := hr
    have hWl : W.length ≤ sp.N := (length_le_time_of_mem _ _ W hW).trans hg.hP
    exact ⟨⟨(length_dec1_le W).trans hWl, pkF_le _ _ _ _⟩, by simp⟩

end Ch

end Foundations.HashSignS
