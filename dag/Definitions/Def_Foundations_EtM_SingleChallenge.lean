import Definitions.Def_Foundations_EtM_OneTime

/-! # Encrypt-then-MAC's single-challenge confidentiality reduction -/
namespace Foundations.EtM.OneTime
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

theorem wrapped {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ limE e) (u : τ) (A : Machine 1) :
    (machCPA secBits pE pM e mac A).runWith O' (Cipher.paramsWord pE) u =
      (uniformWord pM.keyLen).bind fun km => A.runWith
        (EtM.cpaEmu (EtM.params secBits pE pM) (MAC.sign pM mac km) O')
        (Cipher.paramsWord (EtM.params secBits pE pM)) u := by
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
    (A.machine.runOracle A.time (w0 secBits pE pM)) u
  unfold Machine.runWith
  rw [hst, PMF.map_comp]
  exact PMF.map_id _


theorem ssReply (ke : List Bool) (b : Bool) (q : Fin 1 × List Bool) :
    ((Cipher.ssOracle pE e b ke q false).map Prod.fst) =
      (CPACipher.cpaOracle pE (Cipher.enc pE e ke) b q ()).map Prod.fst := by
  unfold Cipher.ssOracle CPACipher.cpaOracle CPACipher.lorPair
  rcases h : decodeArgs 2 q.2 with _ | ⟨_ | ⟨x, _ | ⟨y, _ | ⟨_,_⟩⟩⟩⟩
  all_goals simp only [Bool.false_eq_true,if_false]
  all_goals try (simp; done)
  all_goals split_ifs <;> simp [PMF.map_comp,Function.comp_def]

theorem ssBound (ke : List Bool) (b : Bool) : ∀ q u,
    ∀ r ∈ (Cipher.ssOracle pE e b ke q u).support, r.1.length ≤ limE e := by
  intro q u r hr
  cases u with
  | true =>
    simp [Cipher.ssOracle] at hr
    simp [hr]
  | false =>
    have h : r.1 ∈ ((Cipher.ssOracle pE e b ke q false).map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨r,hr,rfl⟩
    rw [ssReply] at h
    obtain ⟨c,hc,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    rw [← he]
    exact cpaOracle_le pE e ke b _ _ _ hc

theorem emuReply {S T : Type} (p : Cipher.Params) (tag : List Bool → PMF (List Bool))
    (O : Fin 1 × List Bool → StateT S PMF (List Bool)) (U : Fin 1 × List Bool → StateT T PMF (List Bool))
    (s : S) (t : T) (eq : ∀ q, (O q s).map Prod.fst = (U q t).map Prod.fst) (q) :
    ((EtM.cpaEmu p tag O q s).map Prod.fst) = (EtM.cpaEmu p tag U q t).map Prod.fst := by
  unfold EtM.cpaEmu
  split
  · simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
    have h := congrArg (fun P : PMF (List Bool) => P.bind fun c =>
      (tag c).map fun v => encodeTuple [c,v]) (eq q)
    simpa only [PMF.bind_map,Function.comp_def] using h
  · simp

theorem challenge (A : Machine 1)
    (hA : OneQuery A (Cipher.paramsWord (EtM.params secBits pE pM))) (b : Bool) :
    let B := machCPA secBits pE pM e mac A
    ((CPACipher.cpaExp pE (Cipher.enc pE e) b B).map Prod.fst) =
      (Cipher.ssExp pE e b B).map Prod.fst := by
  dsimp only
  unfold CPACipher.cpaExp Cipher.ssExp
  simp only [PMF.map_bind]
  congr 1
  funext ke
  rw [wrapped _ _ _ _ _ _ (cpaOracle_le pE e ke b),wrapped _ _ _ _ _ _ (ssBound pE e ke b)]
  simp only [PMF.map_bind]
  congr 1
  funext km
  exact one_congr hA _ _ _ _ (emuReply _ _ _ _ _ _ (fun q => (ssReply pE e ke b q).symm))

theorem outputs_eq {S T : Type} {P : PMF (List Bool × S)} {Q : PMF (List Bool × T)}
    (h : P.map Prod.fst = Q.map Prod.fst) : outputsOne P = outputsOne Q := by
  have v := congrArg (fun a : PMF (List Bool) => a.toOuterMeasure {x | x = [true]}) h
  simp only [PMF.toOuterMeasure_map_apply] at v
  exact congrArg ENNReal.toReal v

end Foundations.EtM.OneTime
