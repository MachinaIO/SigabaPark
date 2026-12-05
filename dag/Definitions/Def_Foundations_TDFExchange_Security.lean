import Definitions.Def_Foundations_TDFExchange_Machines
import CslibFrontier.Probability.PMF.Support

/-! # Exact transcript and one-wayness reduction for anonymous exchange -/
namespace Foundations.TDFExchange
open SigabaNeo SigabaNeo.Tape Cslib
variable (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig)
local notation "b" => budget p q I
local notation "tp" => TDF.paramsWord p
local notation "kp" => KeyExchange.paramsWord q

def execution (t : TDF.Instance) : KeyExchange.Execution := ⟨t.pk,t.y,t.x,t.x⟩

theorem keyLen (k : List Bool × List Bool) (hk : k ∈ (TDF.keyGen p I).support) :
    k.1.length ≤ b ∧ k.2.length ≤ b := by
  unfold TDF.keyGen out2 Impl.run at hk
  rw [PMF.map_comp,PMF.mem_support_map_iff] at hk
  obtain ⟨w,hw,rfl⟩ := hk
  exact ⟨(SchnorrID.length_getD_decodeTuple_le _ _ _).trans (rawBound p q I _ _ _ hw),
    (SchnorrID.length_getD_decodeTuple_le _ _ _).trans (rawBound p q I _ _ _ hw)⟩

theorem evalLen (pk x y : List Bool) (h : y ∈ (TDF.eval p I pk x).support) : y.length ≤ b := by
  unfold TDF.eval out1 Impl.run at h
  rw [PMF.map_comp,PMF.mem_support_map_iff] at h
  obtain ⟨w,hw,rfl⟩ := h
  exact (SchnorrID.length_getD_decodeTuple_le _ _ _).trans (rawBound p q I _ _ _ hw)

theorem invert_eq (hc : TDF.Correct p I) (pk sk x y : List Bool)
    (hk : (pk,sk) ∈ (TDF.keyGen p I).support) (hx : x ∈ (TDF.samp p I pk).support)
    (hy : y ∈ (TDF.eval p I pk x).support) : TDF.invert p I sk y = PMF.pure x := by
  rw [← PMF.map_id (TDF.invert p I sk y)]
  apply Probability.PMF.map_eq_pure_iff.mpr
  intro z hz
  have h : z ∈ ((TDF.eval p I pk x).bind (TDF.invert p I sk)).support := (PMF.mem_support_bind_iff _ _ _).mpr ⟨y,hy,hz⟩
  rw [(PMF.apply_eq_one_iff _ _).mp (hc.1 _ _ _ hk hx)] at h
  exact h

theorem execute_eq (hc : TDF.Correct p I) :
    KeyExchange.execute q (impl p q I) = (TDF.draw p I).map execution := by
  unfold KeyExchange.execute TDF.draw
  rw [alice1,PMF.map_bind]
  apply Schnorr.bind_congr_on_support
  intro k hk
  have h := keyLen p q I _ hk
  rw [bobLaw _ _ _ _ h.1,PMF.bind_bind,PMF.map_bind]
  apply Schnorr.bind_congr_on_support
  intro x hx
  rw [PMF.bind_map,PMF.map_comp,← PMF.bind_pure_comp]
  apply Schnorr.bind_congr_on_support
  intro y hy
  simp only [Function.comp_apply,alice2 _ _ _ _ _ h.2 (evalLen p q I _ _ _ hy),
    invert_eq p I hc _ _ _ _ hk hx hy,PMF.pure_map,execution]

theorem correct (hc : TDF.Correct p I) : KeyExchange.Correct q (impl p q I) := by
  unfold KeyExchange.Correct prob
  rw [execute_eq _ _ _ hc,(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr]
  · simp
  · rintro e he
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    rfl

theorem game (hc : TDF.Correct p I) (A : Machine) :
    KeyExchange.keGame q (impl p q I) A = TDF.powGame id p I (attacker p q I A) := by
  rw [KeyExchange.keGame,execute_eq _ _ _ hc,PMF.bind_map,TDF.powGame]
  apply Schnorr.bind_congr_on_support
  intro t ht
  unfold TDF.draw at ht
  obtain ⟨k,hk,ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨x,_,ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  simp only [Function.comp_apply,attacker,TDF.view,Machine.run_andThenLin,
    run_two _ _ _ _ _ (bounds p q I).1 (bounds p q I).2.1 (keyLen p q I _ hk).1 (evalLen p q I _ _ _ hy),PMF.pure_bind]
  rfl

end Foundations.TDFExchange
