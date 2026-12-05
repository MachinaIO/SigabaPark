import Theorems.Thm_Foundations_RSATDF_machines_exist
import Definitions.Def_Foundations_TDFExchange_Security
import Definitions.Def_Foundations_TDFExchange_Cost
import Definitions.Def_Foundations_Impl_RSA

open SigabaNeo Foundations

theorem solution  : ∃ C d : ℕ, ∀ (p : TDF.Params) (q : KeyExchange.Params) (rp : RSA.Params) (T k : ℕ)
    (h : (RSA.primePairs rp.primeBits rp.e).Nonempty), RSA.Admissible rp → 1 ≤ q.corrBits →
    let L := (TDF.paramsWord p).length + (KeyExchange.paramsWord q).length +
      C * (rp.primeBits + T + p.secBits + rp.e.size + 1)^d + 2
    (2:ℝ)^p.secBits * (RSATDF.reformatFactor p rp + 2^k * RSATDF.rsaFail rp T) ≤ 2^k →
    (2:ℝ)^q.secBits * (TDFExchange.redK * L^4 : ℕ) ≤ 2^p.secBits →
    ∃ u : Submission (AnonKeyExchange q) RSATDF.rsaRegistry,
      u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [RSATDF.rsaPremise rp k] ∧
      u.N ≤ TDFExchange.honestK * L^20 ∧ Spec (AnonKeyExchange q) RSATDF.rsaRegistry u := by
  obtain ⟨C,d,hm⟩ := Foundations.RSATDF.machines_exist
  refine ⟨C,d,?_⟩
  intro p q rp T k h adm corr L hr hs
  obtain ⟨I,hc,hd,ht⟩ := hm p rp T h adm
  have hb : TDFExchange.budget p q I + 1 ≤ L := by dsimp [TDFExchange.budget,L]; omega
  let u : Submission (AnonKeyExchange q) RSATDF.rsaRegistry :=
    { impl := TDFExchange.impl p q I
      deps := fun i : Fin 2 => if i = 0 then [] else [RSATDF.rsaPremise rp k]
      N := TDFExchange.honestK * L^20 }
  refine ⟨u,rfl,rfl,le_rfl,fun (i : Fin 2) hi => ?_,(TDFExchange.honest_cost p q I).trans (by dsimp [u]; gcongr)⟩
  change if i = 0 then 1 ≤ q.corrBits ∧ KeyExchange.Correct q _ else KeyExchange.EavesdropSecure q _
  split_ifs with eq
  · exact ⟨corr,TDFExchange.correct p q I hc⟩
  · have hard : RSAAssumption.HardAt rp k := hi (RSATDF.rsaPremise rp k) (by simp [u,eq])
    have hw := RSATDF.oneWay_of_dominated p rp h I zero_le_one
      (RSATDF.rsaFail_nonneg rp (by have := adm.1; omega) T) hd hard (by simpa using hr)
    intro A
    have ha : (TDFExchange.attacker p q I A).cost ≤ TDFExchange.redK*L^4*A.cost :=
      (TDFExchange.attacker_cost ..).trans (by gcongr)
    apply NumberKit.winBits_of_reduction (c := 1) (δ := 0) (by norm_num) (by norm_num)
      (Machine.one_le_cost A) _ ha (hw _)
    · simpa using hs
    · change prob (KeyExchange.keGame q (TDFExchange.impl p q I) A) _ ≤ _
      rw [TDFExchange.game p q I hc]
      simp [TDF.owAdv,TDF.powAdv]
