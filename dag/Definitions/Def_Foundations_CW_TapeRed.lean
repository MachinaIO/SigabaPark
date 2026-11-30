import Definitions.Def_Foundations_CW_Machines
import Definitions.Def_Foundations_Impl_CarterWegmanPoly
import Definitions.Def_Foundations_CW_TapeSign
import Definitions.Def_Foundations_CW_TapeRouter
import Definitions.Def_Foundations_CW_RedCost

/-! # The Carter–Wegman tape reduction

Compose the signing layer, the tape freshness monitor, and the hash evaluation layer.
The monitor's degree-six bound is proved in the router module.
-/
namespace Foundations.CWR.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.Relay
set_option maxHeartbeats 4000000
variable (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig)

noncomputable def Rl (A : Machine 1) : Machine 1 :=
  TRelay.trelay (router pM pF) (L1 pM pF A) (w0M pM)

/-- **The PRF adversary `B_F` of Theorem 7.9.** -/
noncomputable def machB (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfE pM pF hashKeyLen eps hImpl) (Fetch.fetch (Rl pM pF A)) []
    (QE pM pF hashKeyLen eps hImpl) (LE pF)

theorem runWith_machB {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (A : Machine 1) (x : List Bool) (t : τ) :
    (machB pM pF hashKeyLen eps hImpl A).runWith O' x t =
      ((Fetch.fetch (Rl pM pF A)).runWith (OjE pM pF hashKeyLen eps hImpl O') x (none, t)).map
        fun r => (r.1, r.2.2) := by
  unfold machB
  refine InlineFwd.runWith_fwdMachine (HfE pM pF hashKeyLen eps hImpl) _ [] _ _ O' encS
    (InvK hashKeyLen) (OjE pM pF hashKeyLen eps hImpl O') (fun o => ?_) ?_ ?_ none
    (fun _ h => by cases h) rfl x t
  · unfold HfE QE; split_ifs <;> simp [fwdF]
  · intro o b s _ hs
    rw [layout_G (Mc := Hm hImpl)]
    simp only [layout_G (Mc := Hm hImpl)]
    by_cases ho : o = 0
    · subst ho
      have h := fwdRuns_of_sruns O' _ _ (sruns_evMain pM pF hashKeyLen eps hImpl) _ ⟨b, s, hs, rfl⟩
      have e1 : (fun u => ProbOracleComp.runWith O'
          (Fev pM pF hashKeyLen eps hImpl (G (Hm hImpl) b (lv [] (encS s)))) u) =
          fun t => (OjE pM pF hashKeyLen eps hImpl O' (0, b) (s, t)).map
            fun r => (G (Hm hImpl) b (lv r.1 (encS r.2.1)), r.2.2) := by
        funext t
        exact law_evMain pM pF hashKeyLen eps hImpl O' b s hs t
      rw [e1] at h
      simpa [HfE] using h
    · have h := fwdRuns_of_sruns O' _ _ (srF (Hm hImpl) hashKeyLen []) _ ⟨b, s, hs, rfl⟩
      have e1 : (fun u => ProbOracleComp.runWith O' (ProbOracleComp.sample
          ((embedF (eW (Hm hImpl)) (G (Hm hImpl) b (lv [] (encS s)))) <$>
          Prog.denote (fetchP hashKeyLen [])
            (fun i => G (Hm hImpl) b (lv [] (encS s)) (eW (Hm hImpl) i)))) u) =
          fun t => (OjE pM pF hashKeyLen eps hImpl O' (o, b) (s, t)).map
            fun r => (G (Hm hImpl) b (lv r.1 (encS r.2.1)), r.2.2) := by
        funext t
        rw [law_fetch _ _ _ O' b s hs t]
        simp [OjE, ho]
      rw [e1] at h
      simpa [HfE, ho] using h
  · intro o b s t _ hs r hr
    unfold LE
    by_cases ho : o = 0
    · simp only [OjE, ho, if_true] at hr
      obtain ⟨h1, h2⟩ := ojE_le pM pF hashKeyLen eps hImpl O' b s t r hr
      exact ⟨h2 ▸ hs, by omega⟩
    · simp only [OjE, ho, if_false] at hr
      rcases s with _ | k
      · simp only [oj1, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨k, hk, rfl⟩ := hr
        exact ⟨fun k' h => by cases h; exact BitString.length_of_mem_support_uniformList hk,
          by simp⟩
      · simp only [oj1, PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨hs, by simp⟩


noncomputable def finish {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (acc : Bool) (xx v : List Bool) (hh : List (List Bool)) (s : σ) : PMF (List Bool × σ) :=
  if acc then (if xx ∈ hh then PMF.pure ([false],s)
    else (O (0,xx) s).map fun r => ([decide (r.1 = v)],r.2))
  else PMF.pure ([false],s)

theorem runWith_Rl (O' : Fin 1 × List Bool → StateT Unit PMF (List Bool)) (A : Machine 1)
    (x : List Bool) (s : Option (List Bool) × Unit) :
    let O := ORf pM pF hashKeyLen eps hImpl O'
    let R := router pM pF
    (Rl pM pF A).runWith O x s =
      ((L1 pM pF A).runWith (histO O) (w0M pM) (s, [])).bind fun r =>
        finish O (R.acc (R.ouRun r.1)) (R.xw r.1) (R.vw r.1) (r.2.2.map Prod.snd) r.2.1 := by
  apply TRelay.runWith_trelay_of_flush _ _ (bounded pM pF)
  intro acc xx v hh b st
  unfold TRelay.finLaw finish
  split_ifs <;> try rfl
  rw [Probability.PMF.bind_congr_on_support _ _ (fun _ =>
    ((ORf pM pF hashKeyLen eps hImpl O' (0, xx) st).map fun r => ([decide (r.1 = v)],r.2)))
    (fun r hr => by rw [(ORf_state pM pF hashKeyLen eps hImpl O' _ st r hr).2]), PMF.bind_const]

theorem verdict (O' : Fin 1 × List Bool → StateT Unit PMF (List Bool)) (o : List Bool)
    (h : List (Fin 1 × List Bool)) (hl : ∀ q ∈ h, q.2.length ≤ LqE pM pF)
    (s : Option (List Bool) × Unit) :
    let R := router pM pF
    (finish (ORf pM pF hashKeyLen eps hImpl O') (R.acc (R.ouRun o)) (R.xw o) (R.vw o)
      (h.map Prod.snd) s).map (fun x => decide (x.1 = [true])) =
    (Fz pM pF hashKeyLen eps hImpl O' ((spec pM pF).ouRun o, (spec pM pF).hsRun h) s).map
      (fun x => decide (x.1 = [true])) := by
  dsimp only
  let μ := ((spec pM pF).ouRun o, (spec pM pF).hsRun h)
  have hc := chk_eval pM pF o μ.2
  change chk pM pF μ = _ at hc
  unfold Fz
  rw [PMF.map_comp]
  change _ = (ORf pM pF hashKeyLen eps hImpl O' (0,qW pM pF μ) s).map
    (fun r => decide ((spec pM pF).oWord ((spec pM pF).anRun ((spec pM pF).anInit μ) r.1) = [true]))
  have hO : ∀ y, oW pF ((spec pM pF).anRun (anI pM pF μ) y) =
      match chk pM pF μ with
      | some (_, v) => if v.length ≤ pF.outLen ∧ y = v then [true] else [false]
      | none => [false] := fun y => oW_anRun pM pF μ y
  simp only [hO]
  by_cases ha : (router pM pF).acc ((router pM pF).ouRun o) = true
  · obtain ⟨m,t,he,hm,ht,hx,hv⟩ := accepted _ _ ha
    have hd := PRFMAC.TapeRed.decodeArgs_encodeTuple [m,t]
    change decodeArgs 2 (encodeTuple [m,t]) = _ at hd
    have hp : parseF pM pF o = some (m,t) := by
      rw [he]; simp [parseF, hd, hm, ht, L]
    rw [hp] at hc
    simp only at hc
    have hmem : (∃ w ∈ μ.2, w.1 = t.take pF.inLen ++ m) ↔ ∃ q ∈ h, q.2 = t.take pF.inLen ++ m :=  hsRun_mem pM pF (t.take pF.inLen ++ m) h hl
    have hb : (t.take pF.inLen ++ m ∈ h.map Prod.snd) ↔
        ∃ q ∈ h, q.2 = t.take pF.inLen ++ m := List.mem_map
    unfold finish
    rw [if_pos ha,hx,hv]
    by_cases hmemb : t.take pF.inLen ++ m ∈ h.map Prod.snd
    · simp only [if_pos (hmem.mpr (hb.mp hmemb))] at hc
      rw [if_pos hmemb]; simp only [hc,PMF.pure_map]; exact (PMF.map_const _ _).symm
    · simp only [if_neg (fun hh => hmemb (hb.mpr (hmem.mp hh)))] at hc
      have hvlen : (t.drop pF.inLen).length ≤ pF.outLen := by
        rw [List.length_drop]; unfold L at ht; omega
      have htlen : t.length ≤ pF.outLen + pF.inLen := by unfold L at ht; omega
      simp [hmemb,hc,qW,htlen,PMF.map_comp,Function.comp_def]
  · have hp : parseF pM pF o = none := by
      cases e : parseF pM pF o with
      | none => rfl
      | some mt =>
        obtain ⟨m,t⟩ := mt
        obtain ⟨hd,hm,ht⟩ := parseF_some _ _ e
        have ho := (EtM.decodeArgs_some hd).2
        exact (ha (ho ▸ complete pM pF m t hm ht)).elim
    rw [hp] at hc
    simp only [finish, if_neg ha, hc,PMF.pure_map]; exact (PMF.map_const _ _).symm

theorem law_machB (g : List Bool → PMF (List Bool)) (hg : PRFMAC.DetFun pF.inLen pF.outLen g)
    (A : Machine 1) :
    ((machB pM pF hashKeyLen eps hImpl A).runWith (PRF.evalOracle pF.inLen g) (PRF.paramsWord pF)
        ()).map (fun x => decide (x.1 = [true])) =
      CarterWegman.gameWith pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF.inLen pF.outLen
        hImpl g A := by
  rw [runWith_machB, Fetch.runWith_fetch, oj_castSucc]
  simp only [OjE, show (1 : Fin 2) ≠ 0 by decide, if_false, oj1, PMF.bind_bind, PMF.pure_bind,
    PMF.map_comp, PMF.map_bind]
  unfold CarterWegman.gameWith
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [runWith_Rl, runWith_L1, PMF.bind_map]
  have h0 : ((), ((some k, ()), ([] : List (Fin 1 × List Bool)))) = fS pF k [] := rfl
  rw [h0]
  have hst := runWith_stateMap (gameO pM pF hashKeyLen eps hImpl g k)
    (OjS pM pF (histO (ORf pM pF hashKeyLen eps hImpl (PRF.evalOracle pF.inLen g)))) (fS pF k)
    (step_map pM pF hashKeyLen eps hImpl g hg k) (A.machine.runOracle A.time (w0M pM)) []
  rw [Machine.runWith, hst, PMF.bind_map, PRFMAC.forgeWith, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hinv := PRFMAC.runWith_support_inv (gameO pM pF hashKeyLen eps hImpl g k)
    (InvSg pM pF hashKeyLen eps hImpl g k) (inv_step pM pF hashKeyLen eps hImpl g hg k)
    (A.machine.runOracle A.time (w0M pM)) [] (fun e he => by cases he) r hr
  simp only [Function.comp_apply, fS]
  rw [← fin_eq_wins pM pF hashKeyLen eps hImpl g hg k r.2 hinv r.1]
  have hhist : ∀ q ∈ histOf pF r.2, q.2.length ≤ LqE pM pF := by
    intro q hq
    simp only [histOf, List.mem_map] at hq
    obtain ⟨e, he, rfl⟩ := hq
    obtain ⟨hm, r, y, w, hr, -, -, -, he2⟩ := hinv e he
    have := length_msg_le pM hm
    simp only [List.length_append, List.length_take]
    unfold LqE; omega
  exact verdict _ _ _ _ _ _ _ _ hhist _

/-- **`B_F` has the reduction law of Theorem 7.9.** -/
theorem reductionLaw_machB (A : Machine 1) :
    CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl A
      (machB pM pF hashKeyLen eps hImpl A) := by
  intro g hg
  rw [← law_machB pM pF hashKeyLen eps hImpl g hg A, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp

noncomputable def KL : ℕ :=
  111 * TRelay.tFactor (router pM pF) (w0M pM).length *
    (InlineFwd.fwdFactor0 (HfS pM pF) (tsgMain pM pF) (LS pF) 0 * InlineFwd.wsFactor 0)

theorem cost_inner_le (A : Machine 1) :
    (Fetch.fetch (Rl pM pF A)).cost ≤ KL pM pF * A.cost := by
  have h1 := Fetch.cost_fetch_le (Rl pM pF A)
  have h2 := TRelay.cost_trelay_le (router pM pF) (L1 pM pF A) (w0M pM)
  have h3 := InlineFwd.cost_fwdMachine_le (HfS pM pF) A [] (tsgMain pM pF) (LS pF)
  unfold Rl at h1
  unfold L1 at h2
  unfold KL
  calc _ ≤ 111 * (TRelay.tFactor (router pM pF) (w0M pM).length *
        (InlineFwd.fwdMachine (HfS pM pF) A [] (tsgMain pM pF) (LS pF)).cost) :=
        h1.trans (Nat.mul_le_mul_left _ h2)
    _ ≤ 111 * (TRelay.tFactor (router pM pF) (w0M pM).length *
        ((InlineFwd.fwdFactor0 (HfS pM pF) (tsgMain pM pF) (LS pF) [].length *
          InlineFwd.wsFactor [].length) * A.cost)) := by gcongr
    _ = _ := by simp only [List.length_nil]; ring

noncomputable def KB : ℕ :=
  ((18 * (360 * 3 ^ 51 * (PZE pM pF hashKeyLen eps + 4) * (PZE pM pF hashKeyLen eps + 226) +
    PQE pM pF hashKeyLen eps) + 1) * 6) * KL pM pF

/-- **The cost of `B_F`**: `≤ KB · (UHF.cost H + 1)^6 · cost A`. -/
theorem cost_machB_le (A : Machine 1) :
    (machB pM pF hashKeyLen eps hImpl A).cost ≤
      KB pM pF hashKeyLen eps * (UHF.cost hImpl + 1) ^ 6 * A.cost := by
  set X := UHF.cost hImpl with hXdef
  have hX : 1 ≤ X := X_ge1 hImpl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX2' : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hNc : Ne pM pF hashKeyLen eps hImpl ≤ PnE pM pF hashKeyLen eps * X := Ne_le pM pF hashKeyLen eps hImpl
  have hNf : 4 * Ne pM pF hashKeyLen eps hImpl + 8 ≤ iF pM pF hashKeyLen eps * X := by
    have h1 := lin_le hX (le_refl 8)
    calc _ ≤ 4 * (PnE pM pF hashKeyLen eps * X) + 8 * X := by omega
      _ = iF pM pF hashKeyLen eps * X := by unfold iF; ring
  have hpA : pcount (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps)) ≤
      iA pM pF hashKeyLen eps * X := by
    have h := pcount_eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps)
    have h1 := lin_le hX (le_refl (2 * pF.inLen + 2 * (pwH pM pF hashKeyLen eps).length + 70))
    calc _ ≤ 10 * (PnE pM pF hashKeyLen eps * X) +
          (2 * pF.inLen + 2 * (pwH pM pF hashKeyLen eps).length + 70) * X := by omega
      _ = iA pM pF hashKeyLen eps * X := by unfold iA; ring
  have hpB : pcount (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) ≤ iB pM pF hashKeyLen eps * X := by
    have h := pcount_eB (Ne pM pF hashKeyLen eps hImpl) pF.outLen
    have h1 := lin_le hX (le_refl (pF.outLen + 100))
    calc _ ≤ 30 * (PnE pM pF hashKeyLen eps * X) + (pF.outLen + 100) * X := by omega
      _ = iB pM pF hashKeyLen eps * X := by unfold iB; ring
  have hpC : pcount (eC pF.outLen) ≤ iC pF * X := by
    have h := pcount_eC pF.outLen
    exact lin_le hX (by unfold iC; omega)
  have hcost := (Hm hImpl).one_le_cost
  have hSc : (Hm hImpl).cost ≤ X := hcost_le hImpl
  have hmS : machStates (Hm hImpl) ≤ 20 * X ^ 2 :=
    (machStates_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSc 2))
  have hmT : machTime (Hm hImpl) ≤ 30 * X ^ 2 :=
    (machTime_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSc 2))
  have hc0 := card_HfE0 pM pF hashKeyLen eps hImpl
  have hc1 := card_HfE1 pM pF hashKeyLen eps hImpl
  have hsA := sizeP (lf_eA _ _ _) hpA
  have hsB := sizeP (lf_eB _ _) hpB
  have hsC := sizeP (lf_eC _) hpC
  have hZ : 1 + ∑ o, (9 + (Fintype.card (HfE pM pF hashKeyLen eps hImpl o).State + 1)) ≤
      PZE pM pF hashKeyLen eps * X ^ 2 := by
    rw [Fin.sum_univ_two, hc1]
    have e1 := lin_le hX2' (le_refl (21 + (fetchP hashKeyLen []).size + 2 * LqE pM pF + 40 +
      (Prog.nop (2 : Fin 42)).size))
    have e2 : 60 * iA pM pF hashKeyLen eps * X ≤ 60 * iA pM pF hashKeyLen eps * X ^ 2 :=
      Nat.mul_le_mul_left _ hX2
    have e3 : 60 * iB pM pF hashKeyLen eps * X ≤ 60 * iB pM pF hashKeyLen eps * X ^ 2 :=
      Nat.mul_le_mul_left _ hX2
    have e4 : 60 * iC pF * X ≤ 60 * iC pF * X ^ 2 := Nat.mul_le_mul_left _ hX2
    calc _ ≤ (21 + (fetchP hashKeyLen []).size + 2 * LqE pM pF + 40 +
          (Prog.nop (2 : Fin 42)).size) * X ^ 2 + 60 * iA pM pF hashKeyLen eps * X ^ 2 +
          60 * iB pM pF hashKeyLen eps * X ^ 2 + 60 * iC pF * X ^ 2 + 20 * X ^ 2 := by omega
      _ = PZE pM pF hashKeyLen eps * X ^ 2 := by unfold PZE; ring
  have htA := tbP (lf_eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps)) hX
    hpA hNf
  have htB := tbP (lf_eB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) hX hpB hNf
  have htC := tbP (lf_eC pF.outLen) hX hpC hNf
  have htZ := tbP lf_nop2 hX (c := 1) (by simp [pcount_nop42]; omega) hNf
  have hQ : QE pM pF hashKeyLen eps hImpl + 2 * LE pF + 30 ≤ PQE pM pF hashKeyLen eps * X ^ 2 := by
    have c1 := lin_le hX2' (le_refl (3 * LqE pM pF + 11))
    have c3 := lin_le hX2' (le_refl (tF hashKeyLen []))
    have c4 := lin_le hX2' (le_refl (2 * (pF.outLen + 1)))
    have c5 := lin_le hX2' (le_refl 32)
    have c6 := lin_le hX2' (le_refl (3 * pF.outLen + 12))
    have hq4 : 4 * Ne pM pF hashKeyLen eps hImpl ≤ 4 * PnE pM pF hashKeyLen eps * X ^ 2 := by
      have := Nat.mul_le_mul_left (PnE pM pF hashKeyLen eps) hX2
      nlinarith
    have hZ7 : 1 * (2 * iF pM pF hashKeyLen eps + 2 * 1 + 5) * X ^ 2 =
        (2 * iF pM pF hashKeyLen eps + 7) * X ^ 2 := by ring
    rw [hZ7] at htZ
    calc _ ≤ (3 * LqE pM pF + 11) * X ^ 2 +
          iA pM pF hashKeyLen eps * (2 * iF pM pF hashKeyLen eps + 2 * iA pM pF hashKeyLen eps + 5) *
            X ^ 2 + 1 * X ^ 2 + 30 * X ^ 2 +
          iB pM pF hashKeyLen eps * (2 * iF pM pF hashKeyLen eps + 2 * iB pM pF hashKeyLen eps + 5) *
            X ^ 2 + (4 * PnE pM pF hashKeyLen eps * X ^ 2 + (3 * pF.outLen + 12) * X ^ 2) +
          iC pF * (2 * iF pM pF hashKeyLen eps + 2 * iC pF + 5) * X ^ 2 +
          (2 * iF pM pF hashKeyLen eps + 7) * X ^ 2 + tF hashKeyLen [] * X ^ 2 +
          2 * (pF.outLen + 1) * X ^ 2 + 32 * X ^ 2 := by
          unfold QE LE tevMain tgY takeTime queryTime ℓe
          omega
      _ = PQE pM pF hashKeyLen eps * X ^ 2 := by unfold PQE; ring
  have hk3 : 3 ^ (Hm hImpl).tapes ≤ X := (pow_tapes_le _).trans hSc
  have hk : (Hm hImpl).tapes ≤ X := (tapes_le _).trans hSc
  have hF := EtMR.factor_le (HfE pM pF hashKeyLen eps hImpl) (QE pM pF hashKeyLen eps hImpl) (LE pF)
    (Hm hImpl).tapes X (PZE pM pF hashKeyLen eps) (PQE pM pF hashKeyLen eps)
    (by simp [mTapes]; ring) hX hk3 hk hZ hQ
  have h1 := InlineFwd.cost_fwdMachine_le (HfE pM pF hashKeyLen eps hImpl) (Fetch.fetch (Rl pM pF A))
    [] (QE pM pF hashKeyLen eps hImpl) (LE pF)
  have h2 := cost_inner_le pM pF A
  have h6 : X ^ 6 ≤ (X + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  unfold machB
  calc _ ≤ (InlineFwd.fwdFactor0 (HfE pM pF hashKeyLen eps hImpl) (QE pM pF hashKeyLen eps hImpl)
        (LE pF) [].length * InlineFwd.wsFactor [].length) * (Fetch.fetch (Rl pM pF A)).cost := h1
    _ ≤ ((18 * (360 * 3 ^ 51 * (PZE pM pF hashKeyLen eps + 4) * (PZE pM pF hashKeyLen eps + 226) +
          PQE pM pF hashKeyLen eps) + 1) * 6 * X ^ 6) * (KL pM pF * A.cost) := Nat.mul_le_mul hF h2
    _ ≤ ((18 * (360 * 3 ^ 51 * (PZE pM pF hashKeyLen eps + 4) * (PZE pM pF hashKeyLen eps + 226) +
          PQE pM pF hashKeyLen eps) + 1) * 6 * (X + 1) ^ 6) * (KL pM pF * A.cost) := by gcongr
    _ = _ := by unfold KB; ring



theorem secure_fixed (pM : MAC.Params) (pF : PRF.Params)
    (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig) (fImpl : Impl PRF.sig) :
    ∃ impl : Impl MAC.sig,
      CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl ∧
      MAC.cost impl ≤ CWM.costK pM pF hashKeyLen eps * (UHF.cost hImpl + PRF.cost fImpl) ^ 12 ∧
      MAC.Correct pM impl ∧
      (pM.keyLen = hashKeyLen + pF.keyLen → PRF.WellFormed pF fImpl → PRF.Secure pF fImpl →
        UHF.EpsDUF (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl → 0 ≤ eps →
        2 ^ (2 * pM.secBits + 4) * (CWR.Tape.KB pM pF hashKeyLen eps * (UHF.cost hImpl + 1) ^ 6) ≤ 2 ^ pF.secBits →
        2 ^ (pM.secBits + 2) * eps ≤ 1 → pM.secBits + 2 ≤ pF.outLen →
        2 * pM.secBits + 1 ≤ pF.inLen → MAC.Secure pM impl) := by
  let impl := CWM.impl pM pF hashKeyLen eps hImpl fImpl
  have h : CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl := CWM.isCWImpl
  refine ⟨impl,h,CWM.cost_le,
    CarterWegman.correct_of_isCWImpl h (CarterWegmanPoly.eval_pure pF fImpl)
      (CarterWegmanPoly.hashDet _ hImpl), ?_⟩
  intro hkey hWF hSec hDUF heps hC hε hm hn
  apply CarterWegmanPoly.secure_of_reduction' h hkey hWF hDUF heps hSec _ hC hε hm hn
  intro A
  exact ⟨CWR.Tape.machB pM pF hashKeyLen eps hImpl A,
    CWR.Tape.reductionLaw_machB pM pF hashKeyLen eps hImpl A,
    CWR.Tape.cost_machB_le pM pF hashKeyLen eps hImpl A⟩

end Foundations.CWR.Tape
