import Definitions.Def_Foundations_NMAC_NestMachine
import Definitions.Def_Foundations_HMAC_PadMachine

/-! # Uniform implementation bounds for NMAC, the two-key nest and HMAC

The same two-cascade evaluator handles both IV conventions. HMAC adds a
deterministic XOR-pad preparation. All constants precede the lengths, pads,
security levels and base implementation. -/

set_option maxHeartbeats 2000000
namespace Foundations.NMAC.Tape

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL
open Foundations.Cascade.Tape Foundations.HashSignU

def pairKey (single : Bool) (k ip op : List Bool) :=
  if single then HMAC.xorW k ip ++ HMAC.xorW k op else k

noncomputable def withPad (single : Bool) (ip op : List Bool) (Z : ℕ) (m : Machine) :=
  if single then (HMAC.PadMachine.mach ip op (lim Z)).andThenLin m else m

theorem det_withPad (single : Bool) (ip op : List Bool) (Z : ℕ) (m : Machine) (h : m.Deterministic) :
    (withPad single ip op Z m).Deterministic := by
  cases single
  · exact h
  · exact Carry.deterministic_andThenLin _ _ (HMAC.PadMachine.det_mach ip op (lim Z)) h

theorem cost_withPad (single : Bool) (ip op : List Bool) (Z : ℕ) (m : Machine) :
    (withPad single ip op Z m).cost ≤ m.cost +
      500000*(GGMHM.KM*(40*lim Z+ip.length+op.length+60)^2)*m.cost := by
  cases single
  · exact Nat.le_add_right .. 
  · exact (Machine.cost_andThenLin_le_mul _ _).trans ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (HMAC.PadMachine.cost_mach ip op (lim Z)))).trans (Nat.le_add_left ..))

theorem family : ∃ C e : ℕ, ∀ (single b : Bool) (s s' κ n ell w : ℕ)
    (tag iv pad ip op : List Bool) (f : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
    (if b then iv.length else w) = κ → (b = true → w = n) → κ+pad.length = n →
    iv.length ≤ κ → w ≤ κ+n → ip.length ≤ w → op.length ≤ w →
    (single = true → ip.length = w ∧ op.length = w) →
    tag.length ≤ 12*(s+s'+κ+n+ell+1) →
    NMAC.Computes (baseP s κ n) f F → PRF.WellFormed (baseP s κ n) f →
    ∃ impl : Impl PRF.sig,
      (∀ k xs, k.length = (if single then w else w+w) → xs.length ≤ ell →
        (∀ a ∈ xs, a.length = n) →
        PRF.evalWith impl tag k (encodeTuple xs) =
          PMF.pure (nestedFun b iv pad w F (pairKey single k ip op) xs)) ∧
      PRF.cost impl ≤ C*((s+s'+κ+n+ell+1)*PRF.cost f)^e := by
  obtain ⟨A,d,hA⟩ := cost_both_uniform
  have aux : ∃ K D : ℕ, ∀ (single b : Bool) (pw iv pad ip op : List Bool) κ n ell w Z (M : Machine),
      1 ≤ Z → pw.length ≤ Z → iv.length ≤ Z → pad.length ≤ Z → ip.length ≤ Z →
      op.length ≤ Z → κ ≤ Z → n ≤ Z → ell ≤ Z → w ≤ Z → M.cost ≤ Z →
      (withPad single ip op Z (bothM b pw iv pad κ n ell w Z M)).cost ≤ K*Z^D := by
    apply Exists.intro; apply Exists.intro
    intro single b pw iv pad ip op κ n ell w Z M hZ hpw hiv hp hi ho hκ hn he hw hM
    apply (cost_withPad _ _ _ _ _).trans
    have hb := hA b pw iv pad κ n ell w Z M hZ hpw hiv hp hκ hn he hw hM
    have h1 := hi.trans (pv (Z := Z))
    have h2 := ho.trans (pv (Z := Z))
    unfold lim
    repeat' (first | with_reducible assumption | with_reducible exact pv |
      with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)
  obtain ⟨K,D,hK⟩ := aux
  refine ⟨K*12^D+1,D+1,?_⟩
  intro single b s s' κ n ell w tag iv pad ip op f F hiv hb hp hi hw hip hop hlen htag hc hf
  let M := f.machine PRF.Alg.eval
  let U := (s+s'+κ+n+ell+1)*PRF.cost f
  let Z := 12*U
  have hc1 : 1 ≤ PRF.cost f := M.one_le_cost
  have hu : s+s'+κ+n+ell+1 ≤ U := Nat.le_mul_of_pos_right _ hc1
  have hm : M.cost ≤ U := Nat.le_mul_of_pos_left _ (by omega)
  have hU : 1 ≤ U := by omega
  have sz : 12*(s+s'+κ+n+ell+1) ≤ Z := Nat.mul_le_mul_left 12 hu
  have zu : U ≤ Z := Nat.le_mul_of_pos_left _ (by decide)
  have pwlen : (baseW s κ n).length = 2*s+4*κ+2*n+4 := by
    simp [baseW,baseP,NMAC.prfP,PRF.paramsWord,length_encodeTuple,unary]; omega
  have hF := NMAC.length_of_computes _ _ _ hc hf rfl
  let m := bothM b (baseW s κ n) iv pad κ n ell w Z M
  have keylen (k : List Bool) (hk : k.length = (if single then w else w+w)) :
      (pairKey single k ip op).length = w+w := by
    cases single <;> simp_all [pairKey,HMAC.xorW]
  by_cases pos : 0 < κ
  · let P := withPad single ip op Z m
    have hd : P.Deterministic := det_withPad single ip op Z m
      (det_bothM _ _ _ _ _ _ _ _ _ _ (f.deterministic PRF.Alg.eval rfl))
    refine ⟨wrap P hd, ?_, ?_⟩
    · intro k xs hk he hl
      have hraw := raw_prf s κ n f F hc hf pos
      have hrun (tg : List Bool) (ht : tg.length ≤ Z) :=
        run_bothM b (baseW s κ n) tg iv pad (pairKey single k ip op) κ n ell w Z M F xs
          (keylen k hk) hiv hb hp he hl ht (by omega) (by omega) (by omega) (by omega) hF hraw
      have h : P.run (encodeTuple [tag,k,encodeTuple xs]) =
          PMF.pure (MultiTapeTM.frame (nestedFun b iv pad w F (pairKey single k ip op) xs)) := by
        cases single
        · exact hrun tag (by omega)
        · obtain ⟨ei,eo⟩ := hlen rfl
          have hk' : k.length = w := hk
          have hx : (encodeTuple xs).length ≤ Z*(2*Z+1) := by
            rw [Glue.length_encodeTuple_eq xs n hl]
            exact Nat.mul_le_mul (by omega) (by omega)
          change ((HMAC.PadMachine.mach ip op (lim Z)).andThenLin m).run _ = _
          rw [Machine.run_andThenLin, HMAC.PadMachine.run_mach _ _ _ _ _ _
            (hk'.trans ei.symm) (hk'.trans eo.symm) (by rw [PRFMAC.length_three,lim]; nlinarith), PMF.pure_bind]
          exact hrun [] (by simp)
      rw [wrap_eval, h, PMF.pure_map, ← Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single]
    · have h := hK single b (baseW s κ n) iv pad ip op κ n ell w Z M (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      change P.cost ≤ (K*12^D+1)*U^(D+1)
      have heq : K*Z^D = (K*12^D)*U^D := by dsimp only [Z]; rw [mul_pow, Nat.mul_assoc]
      exact h.trans (heq ▸ Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hU (by omega)))
  · let z := StreamCipher.zeroMachine M
    have hd : z.Deterministic := f.deterministic PRF.Alg.eval rfl
    refine ⟨wrap z hd, ?_, ?_⟩
    · intro k xs hk he hl
      let pair := pairKey single k ip op
      have hpair : pair.length = w+w := keylen k hk
      have hlenC (y : List Bool) (ys : List (List Bool)) (hy : y.length = w) (hys : ∀ a ∈ ys, a.length = n) :
          (runC b iv F y ys).length = κ := by
        apply NMAC.length_cascade F κ n hF
        · cases b <;> simp_all [keyW]
        · cases b <;> simp_all [blocksW]
      have hin := hlenC (pair.take w) xs (by simp [hpair]) hl
      have hout := hlenC (pair.drop w) [runC b iv F (pair.take w) xs ++ pad] (by simp [hpair])
        (by simp [hin,hp])
      have hz : nestedFun b iv pad w F pair xs = [] := List.length_eq_zero_iff.mp (by
        change (runC b iv F (pair.drop w) _).length = 0; omega)
      rw [wrap_eval, hz, StreamCipher.run_zeroMachine, PMF.pure_map]
      simp [StreamCipher.dec1,StreamCipher.decodeTuple_one_nil]
    · have hc' : z.cost ≤ M.cost := by change 0+M.descLen ≤ M.time+M.descLen; omega
      exact (hc'.trans hm).trans ((Nat.le_self_pow (by omega : D+1 ≠ 0) U).trans
        (Nat.le_mul_of_pos_left _ (by omega)))

end Foundations.NMAC.Tape
