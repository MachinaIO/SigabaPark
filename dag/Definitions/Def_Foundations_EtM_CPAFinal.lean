import Definitions.Def_Foundations_EtM_CPALaw

/-!
# `B_cpa` as an explicit machine with the reduction law

`machCPA A = fwdMachine Hf (Fetch.fetch A) [] Q L` (`Def_Foundations_InlineForward`,
`Def_Foundations_ElGamal_Fetch`): `A` fetches its input on a new channel `1`, whose routine
(`fetchP`) draws `k_m` at this (first) query and answers `Cipher.paramsWord (params λ pE pM)`;
channel `0`'s routine is `mainM` (`Def_Foundations_EtM_CPAMain`). **`cpaReductionLaw_machCPA`**:
`machCPA A` has the law `EtM.CPAReductionLaw` of Theorem 9.2.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM

/-! ### The fetch routine -/

section FetchR

variable (Mc : Machine) (n : ℕ) (w₀ : List Bool)

/-- The bound of the view tapes of the fetch program. -/
def ℓF : Fin 42 → ℕ := fun _ => w₀.length + n + 2

/-- The fetch routine. -/
noncomputable def fetchR := liftOps (ops' := 1) (viewPhase Mc (fetchP n w₀))

/-- Its clock. -/
noncomputable def tF : ℕ := Prog.timeBoundT (fetchP n w₀) (ℓF n w₀)

theorem srF : SRuns (fetchR Mc n w₀) (tF n w₀)
    (fun s => ∃ q ko, InvK n ko ∧ s = G Mc q (lv [] (encS ko)))
    (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
      Prog.denote (fetchP n w₀) (fun i => s (eW Mc i)))) :=
  ((srunsView Mc _ (wf_fetchP n w₀) (ℓF n w₀)).lift).mono le_rfl fun s ⟨q, ko, hk, hs⟩ => by
    subst hs; rw [G_comp]
    have := length_encS_le hk
    exact fits_lv (by simp) (show _ ≤ w₀.length + n + 2 by omega)

/-- **The joint oracle on channel `1`**: draw the key at the first query, answer `w₀`. -/
noncomputable def oj1 {τ : Type} (ko : Option (List Bool)) (u : τ) :
    PMF (List Bool × (Option (List Bool) × τ)) :=
  match ko with
  | none => (uniformWord n).bind fun k => PMF.pure (w₀, (some k, u))
  | some k => PMF.pure (w₀, (some k, u))

theorem law_fetch {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool)
    (ko : Option (List Bool)) (hk : InvK n ko) (u : τ) :
    ProbOracleComp.runWith O' (ProbOracleComp.sample ((embedF (eW Mc) (G Mc q (lv [] (encS ko)))) <$>
      Prog.denote (fetchP n w₀) (fun i => G Mc q (lv [] (encS ko)) (eW Mc i)))) u =
      (oj1 n w₀ ko u).map fun r => (G Mc q (lv r.1 (encS r.2.1)), r.2.2) := by
  rw [ProbOracleComp.runWith_sample, eval_view]
  rcases ko with _ | k
  · rw [show encS none = [] from rfl, law_fetchP_blank, PMF.map_comp, PMF.map_comp, oj1,
      PMF.map_bind, ← PMF.bind_pure_comp]
    congr 1
    funext k
    simp [encS]
  · rw [show encS (some k) = true :: k from rfl, law_fetchP_some, PMF.pure_map, PMF.pure_map, oj1,
      PMF.pure_map]
    rfl

end FetchR

/-! ### The forwarding routines and the joint oracle -/

section Red

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

/-- The fixed input of `A`. -/
def w0 : List Bool := Cipher.paramsWord (EtM.params secBits pE pM)

/-- **The forwarding routines** of `B_cpa`. -/
noncomputable def HfC : Fin 2 → Relay.FwdRoutine (42 + mTapes (Sm mac) + 3) 1 := fun o =>
  if o = 0 then fwdF (mainM pE pM e mac) (tMain pE pM e mac)
  else fwdF (fetchR (Sm mac) pM.keyLen (w0 secBits pE pM)) (tF pM.keyLen (w0 secBits pE pM))

/-- **The joint oracle** of `B_cpa` (the key, if drawn, and the host's state). -/
noncomputable def OjC {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (Option (List Bool) × τ) PMF (List Bool) := fun qq st =>
  if qq.1 = 0 then oj0 secBits pE pM mac O' qq.2 st.1 st.2
  else oj1 pM.keyLen (w0 secBits pE pM) st.1 st.2

/-- The bound of the answers. -/
def LC : ℕ := (w0 secBits pE pM).length + 2 * limE e + 2 * (Sm mac).time + 2

/-- The bound of the clocks. -/
noncomputable def QC : ℕ := tMain pE pM e mac + tF pM.keyLen (w0 secBits pE pM)

/-- **`B_cpa`.** -/
noncomputable def machCPA (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfC secBits pE pM e mac) (Fetch.fetch A) [] (QC secBits pE pM e mac)
    (LC secBits pE pM e mac)

theorem hQ_C (o : Fin 2) : (HfC secBits pE pM e mac o).time ≤ QC secBits pE pM e mac := by
  unfold HfC QC
  split_ifs <;> simp [fwdF]

theorem hH_C {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ limE e) (o : Fin 2) (b : List Bool)
    (s : Option (List Bool)) (hs : InvK pM.keyLen s) :
    Relay.FwdRuns O' (HfC secBits pE pM e mac o) (Inline.layout b [] (encS s))
      (fun t => (OjC secBits pE pM mac O' (o, b) (s, t)).map
        fun r => (Inline.layout b r.1 (encS r.2.1), r.2.2)) := by
  rw [layout_G (Mc := Sm mac)]
  simp only [layout_G (Mc := Sm mac)]
  by_cases ho : o = 0
  · subst ho
    obtain ⟨F, hF, hFeq⟩ := sruns_main pE pM e mac
    have h := fwdRuns_of_sruns O' _ _ hF _ ⟨b, s, hs, rfl⟩
    have e1 : (fun u => ProbOracleComp.runWith O' (F (G (Sm mac) b (lv [] (encS s)))) u) =
        fun t => (OjC secBits pE pM mac O' (0, b) (s, t)).map
          fun r => (G (Sm mac) b (lv r.1 (encS r.2.1)), r.2.2) := by
      funext t
      exact law_main secBits pE pM e mac O' hO' F hFeq b s hs t
    rw [e1] at h
    simpa [HfC] using h
  · have h := fwdRuns_of_sruns O' _ _ (srF (Sm mac) pM.keyLen (w0 secBits pE pM)) _ ⟨b, s, hs, rfl⟩
    have e1 : (fun u => ProbOracleComp.runWith O' (ProbOracleComp.sample
        ((embedF (eW (Sm mac)) (G (Sm mac) b (lv [] (encS s)))) <$>
        Prog.denote (fetchP pM.keyLen (w0 secBits pE pM))
          (fun i => G (Sm mac) b (lv [] (encS s)) (eW (Sm mac) i)))) u) =
        fun t => (OjC secBits pE pM mac O' (o, b) (s, t)).map
          fun r => (G (Sm mac) b (lv r.1 (encS r.2.1)), r.2.2) := by
      funext t
      rw [law_fetch _ _ _ O' b s hs t]
      simp [OjC, ho]
    rw [e1] at h
    simpa [HfC, ho] using h

end Red

/-! ### The invariant and the reduction law -/

section Law

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

theorem hInv_C {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ limE e) (o : Fin 2) (b : List Bool)
    (s : Option (List Bool)) (t : τ) (hs : InvK pM.keyLen s) :
    ∀ r ∈ (OjC secBits pE pM mac O' (o, b) (s, t)).support,
      InvK pM.keyLen r.2.1 ∧ r.1.length ≤ LC secBits pE pM e mac := by
  intro r hr
  unfold LC
  by_cases ho : o = 0
  · simp only [OjC, ho, if_true] at hr
    rcases s with _ | k
    · simp only [oj0, PMF.mem_support_pure_iff] at hr
      rw [hr]
      refine ⟨fun k' h => by simp at h, ?_⟩
      simp
    · simp only [oj0, EtM.cpaEmu, PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      refine ⟨hs, ?_⟩
      split_ifs at hr' with hv
      · obtain ⟨c, hc, hr'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr'
        obtain ⟨tg, htg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr'
        have h1 := hO' _ _ c hc
        have h2 := EtM.tagLe pM mac k c.1 tg htg
        simp only [EtM.tagCap] at h2
        rw [len_pair]
        simp only [Sm]
        omega
      · rw [PMF.mem_support_pure_iff] at hr'; subst hr'; simp
  · simp only [OjC, ho, if_false] at hr
    rcases s with _ | k
    · simp only [oj1, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact ⟨fun k' h => by cases h; exact BitString.length_of_mem_support_uniformList hk,
        by simp; omega⟩
    · simp only [oj1, PMF.mem_support_pure_iff] at hr; subst hr
      exact ⟨hs, by simp; omega⟩

theorem cpaOracle_le (ke : List Bool) (b : Bool) :
    ∀ q u, ∀ r ∈ (CPACipher.cpaOracle pE (Cipher.enc pE e ke) b q u).support,
      r.1.length ≤ limE e := by
  intro q u r hr
  unfold CPACipher.cpaOracle at hr
  split at hr
  · obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact ElGamalR.length_enc_le pE e ke _ c hc
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; simp

/-- **`B_cpa` has the reduction law of Theorem 9.2.** -/
theorem cpaReductionLaw_machCPA (A : Machine 1) :
    EtM.CPAReductionLaw secBits pE pM e mac A (machCPA secBits pE pM e mac A) := by
  intro ke hke b
  set O' := CPACipher.cpaOracle pE (Cipher.enc pE e ke) b
  have hO' := cpaOracle_le pE e ke b
  unfold machCPA
  rw [InlineFwd.runWith_fwdMachine (HfC secBits pE pM e mac) (Fetch.fetch A) [] _ _ O' encS
    (InvK pM.keyLen) (OjC secBits pE pM mac O') (hQ_C secBits pE pM e mac)
    (fun o b' s _ hs => hH_C secBits pE pM e mac O' hO' o b' s hs)
    (fun o b' s t _ hs => hInv_C secBits pE pM e mac O' hO' o b' s t hs) none
    (fun _ h => by cases h) rfl, Fetch.runWith_fetch]
  simp only [OjC, show (1 : Fin 2) ≠ 0 by decide, if_false, oj1, PMF.bind_bind, PMF.pure_bind,
    PMF.map_bind]
  refine congrArg _ (funext fun k => ?_)
  have hst := Relay.runWith_stateMap
    (EtM.cpaEmu (EtM.params secBits pE pM) (MAC.sign pM mac k) O')
    (fun q => OjC secBits pE pM mac O' (q.1.castSucc, q.2)) (fun u => (some k, u))
    (fun q u => by
      have hq0 : q.1.castSucc = (0 : Fin 2) := by
        have : q.1 = 0 := Subsingleton.elim _ _
        rw [this]; rfl
      have hq : ((0 : Fin 1), q.2) = q := by
        have : q.1 = 0 := Subsingleton.elim _ _
        rw [← this]
      simp only [OjC, hq0, if_true, oj0, hq])
    (A.machine.runOracle A.time (w0 secBits pE pM)) ()
  unfold Machine.runWith
  rw [hst, PMF.map_comp]
  exact PMF.map_id _

end Law

end Foundations.EtMR
