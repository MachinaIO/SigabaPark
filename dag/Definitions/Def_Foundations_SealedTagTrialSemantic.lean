import Definitions.Def_Foundations_SealedTagTrialDriver
import Definitions.Def_Foundations_SealedTagHiddenTags

/-! Identify the physical stopped trial, including the full MAC challenger log, with the online security game. -/
namespace Foundations.SealedTagTrialSemantic
open SigabaNeo Cslib Turing Probability.PMF
open SealedTagOneSignature (History W record wire signed candidate localOracle)
abbrev Log := List (W × W)
noncomputable def uncapped (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ)
    (q : Fin 1 × W) (s : History × Log) :=
  (MAC.signOracle p I k (0,SealedTagTrialRequest.request p j q.2 s.1) s.2).bind fun z =>
    (SealedTagTrialExchange.result p v n t j (I.machine MAC.Alg.sign).time q.2 s.1 z.1).map fun r => (r.1,r.2,z.2)
theorem removeCap (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (A : Machine 1) (x : W) :
    let R := (I.machine MAC.Alg.sign).time
    let a := SealedTagTrialDriver.config p A R v n t j
    A.runWith (SealedTagTrialDriver.encryption a (MAC.signOracle p I k)) x ([],[]) =
      A.runWith (uncapped p I k v n t j) x ([],[]) := by
  intro R a
  symm
  apply PKE.runWith_congr_budget _ _ (fun s : History × Log => s.1.length) A.time _ _ (MultiTapePTM.query_bounds_runOracle ..).1 _ (by simp)
  · intro q s h
    simp [uncapped,SealedTagTrialDriver.encryption,SealedTagTrialPorts.host,a,SealedTagTrialDriver.config,
      SealedTagTrialCap.message, Nat.ne_of_lt h,R]
  · intro q s z hz
    unfold uncapped at hz
    obtain ⟨y,hy,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨z',hw,ze⟩ := (PMF.mem_support_map_iff ..).mp hr
    subst z
    unfold SealedTagTrialExchange.result SealedTagTrialReply.outcome at hw
    split at hw
    · obtain ⟨iv,hi,h⟩ := (PMF.mem_support_bind_iff ..).mp hw
      obtain ⟨pad,hp,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      simp
    · rw [PMF.mem_support_pure_iff] at hw;subst z';simp
theorem draw (v n : ℕ) (keep : Bool) (m tag : W) (s : History) :
    SealedTagTrialReply.outcome v n keep true m tag s=
      (uniformOfFintype (BitString v × BitString n)).map (fun z =>
        let r := record keep m tag (PRF.funWord z.1) (PRF.funWord z.2)
        (wire r,r::s)) := by
  rw [←uniformOfFintype_prod (BitString v) (BitString n),PMF.map_bind]
  simp only [SealedTagTrialReply.outcome,ite_true,uniformWord,BitString.uniformList,PMF.bind_map,PMF.map_comp]
  rfl
theorem coupling (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (q : Fin 1 × W) (rs : History) :
    uncapped p I k v n t j q (rs,signed rs)=
      (localOracle p I k v n t j true q rs).map (fun r => (r.1,r.2,signed r.2)) := by
  by_cases hm : MAC.IsMsg p q.2
  · by_cases hj : rs.length=j
    · simp only [uncapped,SealedTagTrialRequest.request,hm,hj,and_self,ite_true,MAC.signOracle,
        PMF.bind_map,Function.comp_apply,SealedTagTrialExchange.result,decide_true,localOracle,
        Bool.not_true,Bool.true_and,Bool.false_eq_true,ite_false,PMF.map_bind,PMF.map_comp]
      conv_rhs =>
        simp only [←PMF.bind_pure_comp,Function.comp_def]
        rw [PMF.bind_comm]
      apply bind_congr_on_support
      intro tag htag
      have len := OneAssociatedHostLaw.replies p I k q.2 (signed rs) (tag,signed rs++[(q.2,tag)]) (by
        rw [MAC.signOracle,if_pos hm];exact (PMF.mem_support_map_iff ..).mpr ⟨tag,htag,rfl⟩)
      dsimp at len
      simp only [Function.comp_apply,List.take_of_length_le len,draw,PMF.map_comp]
      simp [←PMF.bind_pure_comp,Function.comp_def,SealedTagOneSignature.history]
    · simp [uncapped,SealedTagTrialRequest.request,hm,hj,SealedTagSigningGate.neutral,SealedTagTrialExchange.result,
        localOracle,draw,SealedTagTrialReply.zeroTag,PMF.map_comp,PMF.pure_map,PMF.map_bind,←PMF.bind_pure_comp,Function.comp_def,SealedTagOneSignature.history]
  · simp [uncapped,SealedTagTrialRequest.request,hm,SealedTagSigningGate.neutral,SealedTagTrialExchange.result,
      SealedTagTrialReply.outcome,localOracle]
theorem faithful (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (A : Machine 1) (x : W) :
    (SealedTagTrialDriver.machine p A (I.machine MAC.Alg.sign).time v n t j).runWith (MAC.signOracle p I k) x [] =
      (A.runWith (localOracle p I k v n t j true) x []).map (fun z => (candidate n t z.1 z.2,signed z.2)) := by
  rw [SealedTagTrialDriver.run,removeCap]
  have h := Relay.runWith_stateMap (localOracle p I k v n t j true) (uncapped p I k v n t j)
    (fun s => (s,signed s)) (coupling p I k v n t j) (A.machine.runOracle A.time x) []
  change A.runWith _ x ([],[]) = (A.runWith _ x []).map _ at h
  rw [h,PMF.map_comp]
  rfl
end Foundations.SealedTagTrialSemantic
