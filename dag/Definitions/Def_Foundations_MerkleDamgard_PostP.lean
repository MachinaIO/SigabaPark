import Definitions.Def_Foundations_MerkleDamgard_DecodeP
import Definitions.Def_Foundations_MerkleDamgard_QCost
/-!
# Merkle–Damgård collision extraction using the polynomial decoding machine

The adversary output first passes through the checked tape decoder. Reordering,
compression and backward comparison use the explicit loop machines.
-/
namespace Foundations.MerkleDamgard.MDP
open SigabaNeo SigabaNeo.Tape Cslib Turing MDL MDQ
variable (q : Params) (k : ℕ)

noncomputable def postMP (Mh : Machine) (T : ℕ) : Machine :=
  (Carry.onFirst (decMP q) (n1B q T)).andThenLin ((rdM q T).andThenLin (hashQ q k Mh T))

/-- The post-processing of an implementation of the compression function. -/
noncomputable def postQP (implh : Impl CRHash.sig) : Machine :=
  postMP q k (implh.machine CRHash.Alg.hash) (setupTime implh)

theorem deterministic_postMP (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (postMP q k Mh T).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (deterministic_decMP q) _)
    (Carry.deterministic_andThenLin _ _
      (XProg.deterministic_toMachineT _ coinFree_rdProg _ _ _)
      (deterministic_hashQ q k Mh hMh T))

theorem deterministic_postQP (implh : Impl CRHash.sig) : (postQP q k implh).Deterministic :=
  deterministic_postMP q k _ (implh.deterministic CRHash.Alg.hash rfl) _

section Law

variable (Mh : Machine) (F : List Bool → List Bool) (l : List Bool) (T : ℕ)
  (hq : q.Valid)
  (hF : ∀ x : List Bool, x.length = q.chainLen + q.blockLen →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, x])).support, w = MultiTapeTM.frame (F x))
  (hFl : ∀ x : List Bool, x.length = q.chainLen + q.blockLen → (F x).length = q.chainLen)
  (hl : l.length ≤ T)

include hq hF hFl hl in
/-- **The output law of the explicit post-processing.** -/
theorem run_postMP (out : List Bool) (hout : out.length ≤ outBound q) :
    (postMP q k Mh T).run (encodeTuple [out, l]) = PMF.pure (post q F out) := by
  obtain ⟨d1, d2, d3, d4⟩ := decP_props q hq out
  have r3 := padMax_le_recMax q
  rw [postMP, Machine.run_andThenLin, Prog.encodeTuple_cons,
    Carry.run_onFirst _ _ _ _ (by
      simp only [List.length_append, Prog.length_frame, MDL.length_encodeTuple, List.map,
        List.sum_cons, List.sum_nil, n1B]; omega),
    run_decMP q hq _ hout, PMF.pure_map, PMF.pure_bind, Machine.run_andThenLin,
    Prog.encodeTuple_single, rdM, run_toMachineT_pure wf_rdProg coinFree_rdProg _ _ (by
      simp only [List.length_append, Prog.length_frame, decT, MDL.length_encodeTuple, List.map,
        List.sum_cons, List.sum_nil, rdB]; omega),
    decT, run_rdProg, PMF.pure_bind]
  exact run_hashQ_post q k Mh F l T hq hF hFl hl out

end Law

/-- **The explicit post-processing meets the bounded interface.** -/
theorem postSpecB_postQP (hq : q.Valid) (hn : 0 < q.chainLen) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (hParams q k) implh) :
    PostSpecB q k implh f (postQP q k implh) := by
  intro Λ hΛ out hout
  exact run_postMP q k _ (f Λ) Λ (setupTime implh) hq (hF_of q k hn implh f hc hwd Λ hΛ)
    (length_f_of_wd q k implh f hc hwd Λ hΛ) (length_le_of_mem_setup _ implh Λ hΛ) out hout

/-- Isolate the compression-loop coefficient. The reorder clock is that of one
fixed program and can be chosen before all compression parameters. -/
theorem cost_postQP_of_hash (A B : ℕ) (hR : P2 rdProg A B) (CH : ℕ)
    (hCH : ∀ (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
      (hashQ q k Mh T).cost ≤ CH * c^10) :
    ∀ implh : Impl CRHash.sig, (postQP q k implh).cost ≤
      (500000 * ((8*outBound q+15921416)*(decMP q).cost) *
       (500000*(4*((A+2*B+4)*(rdB q 0+4)^2+(XProg.toMachineT rdProg 0 9 0).descLen))*CH)) *
       CRHash.cost implh^13 := by
  set κ := rdB q 0 + 4
  set R1 := (A + 2 * B + 4) * κ ^ 2 + (XProg.toMachineT rdProg 0 9 0).descLen
  set F1 := 8 * outBound q + 15921416
  intro implh
  set S := implh.machine CRHash.Alg.setup
  set Mh := implh.machine CRHash.Alg.hash
  set c := CRHash.cost implh
  set T := setupTime implh
  have hc : c = S.time + Mh.time + (S.descLen + Mh.descLen) := rfl
  have hT : T = S.time := rfl
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost (by unfold Machine.cost; omega)
  have hMc : Mh.cost ≤ c := by unfold Machine.cost; omega
  have hTc : T ≤ c := by omega
  -- the decoding stage
  have h1 : (Carry.onFirst (decMP q) (n1B q T)).cost ≤ F1 * (decMP q).cost * c := by
    have h := Carry.cost_onFirst_le (decMP q) (n1B q T)
    have e : Carry.onFirstFactor (n1B q T) ≤ F1 * c := by
      unfold Carry.onFirstFactor n1B
      have : (8 * outBound q + 15921408) ≤ (8 * outBound q + 15921408) * c :=
        Nat.le_mul_of_pos_right _ hc1
      simp only [F1]
      nlinarith
    calc _ ≤ Carry.onFirstFactor (n1B q T) * (decMP q).cost := h
      _ ≤ F1 * c * (decMP q).cost := Nat.mul_le_mul_right _ e
      _ = _ := by ring
  -- the reorder
  have h2 : (rdM q T).cost ≤ 4 * R1 * c ^ 2 := by
    have h := cost_toMachineT_le hR 0 9 (rdB q T) κ c (by
      have := rdB_eq q T
      have e : κ * (c + 1) = κ * c + κ := by ring
      have : 4 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
      simp only [κ] at e this ⊢; omega)
    have e : (c + 1) ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    calc (rdM q T).cost ≤ R1 * (c + 1) ^ 2 := h
      _ ≤ R1 * (4 * c ^ 2) := Nat.mul_le_mul_left _ e
      _ = _ := by ring
  have h3 := hCH Mh T c hc1 hMc hTc
  have h4 := Machine.cost_andThenLin_le_mul (rdM q T) (hashQ q k Mh T)
  have h5 := Machine.cost_andThenLin_le_mul (Carry.onFirst (decMP q) (n1B q T))
    ((rdM q T).andThenLin (hashQ q k Mh T))
  have h6 : ((rdM q T).andThenLin (hashQ q k Mh T)).cost ≤ 500000 * (4 * R1) * CH * c ^ 12 := by
    calc _ ≤ 500000 * (rdM q T).cost * (hashQ q k Mh T).cost := h4
      _ ≤ 500000 * (4 * R1 * c ^ 2) * (CH * c ^ 10) := by gcongr
      _ = _ := by ring
  show (postMP q k Mh T).cost ≤ _
  calc (postMP q k Mh T).cost ≤ 500000 * (Carry.onFirst (decMP q) (n1B q T)).cost *
        ((rdM q T).andThenLin (hashQ q k Mh T)).cost := h5
    _ ≤ 500000 * (F1 * (decMP q).cost * c) * (500000 * (4 * R1) * CH * c ^ 12) := by gcongr
    _ = _ := by ring

theorem reductionP (sb : ℕ) (hq : q.Valid) (hn : 0 < q.chainLen) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (hParams q k) implh) (A : Machine) :
    IsReduction q k sb implh f A (wrapperP q k sb implh (postQP q k implh) A) :=
  isReduction_wrapperP q k sb implh f _ (postSpecB_postQP q k hq hn implh f hc hwd) A

end Foundations.MerkleDamgard.MDP
