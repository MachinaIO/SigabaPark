import Definitions.Def_Foundations_GQUnitCheck
import Definitions.Def_Foundations_SigmaGate

/-! # A GQ verification machine for arbitrary input strings
For public modulus n and exponent e the input fields are the claimed public
key, commitment, challenge and response. Each field has W payload bits.
The verifier checks exact framing, the three canonical unit representatives,
the challenge range, and the GQ verification equation. -/
namespace Foundations.GQChecked
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib GQTape
open RSAHashWires RSAHashStages ShamirRoot GQUnitCheck SigmaGate LamportCanonU

abbrev Wd := List Bool
def sizes (W : ℕ) := [W,W,W,W]
def packet (W a t c z : ℕ) := encodeTuple [toBits W a,toBits W t,toBits W c,toBits W z]
def reject := encodeTuple [[false]]
def unitArg (W n j : ℕ) := tuple [.reg j,.literal (toBits W n)]
def challengeArg (W e : ℕ) := Expr.cat (.reg 2) (.literal (toBits W e))
def verifyArg (W n e : ℕ) := tuple [.literal (toBits W n),.literal (toBits W e),.reg 0,.reg 1,.reg 2,.reg 3]
noncomputable def unitGuard (W n j : ℕ) (body : Stage) :=
  gated (sizes W) (unitArg W n j) (check W) body reject
noncomputable def core (W n e : ℕ) :=
  unitGuard W n 0 (unitGuard W n 1 (unitGuard W n 3
    (gated (sizes W) (challengeArg W e) (RSAHashUnitBranch.diff true W)
      (seq (route (sizes W) (verifyArg W n e)) (verify W W W)) reject)))
def pattern (W : ℕ) := fields (List.replicate W none) 4
noncomputable def validator (W n e : ℕ) := (SigmaPacket.machine (pattern W) (packet W 0 0 0 0)).andThenLin (core W n e).M

abbrev UnitRep (a n : ℕ) := a<n ∧ a.Coprime n
abbrev Valid (n e a t c z : ℕ) := UnitRep a n ∧ UnitRep t n ∧ UnitRep z n ∧ c<e ∧
  (z:ZMod n)^e=(t:ZMod n)*(a:ZMod n)^c

theorem core_law (W n e a t c z : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^W) (he : e<2^W)
    (ha : a<2^W) (ht : t<2^W) (hc : c<2^W) (hz : z<2^W) :
    (core W n e).M.run (packet W a t c z) = PMF.pure (encodeTuple [[decide (Valid n e a t c z)]]) := by
  let ws := [toBits W a,toBits W t,toBits W c,toBits W z]
  have hs : ws.map List.length=sizes W := by simp [ws,sizes]
  have gate (j v : ℕ) (hv : v<2^W) (hj : ws[j]?.getD []=toBits W v) (body : Stage) :
      (unitGuard W n j body).M.run (encodeTuple ws) = if _ : UnitRep v n then body.M.run (encodeTuple ws) else PMF.pure reject := by
    have h := run_gated (sizes W) (unitArg W n j) (check W) body reject ws hs (decide (UnitRep v n))
      (by simpa [unitArg,eval,hj] using run_check W n v hn hw hv)
    simpa [unitGuard] using h
  have hW : 0<W := by cases W <;> simp_all
  have lim := run_gated (sizes W) (challengeArg W e) (RSAHashUnitBranch.diff true W) (seq (route (sizes W) (verifyArg W n e)) (verify W W W)) reject ws hs (decide (c<e))
    (by simpa [ws,challengeArg,eval,RSAHashUnitBranch.diff] using RSAHashDifference.run_machine true W c e hW hc he (by simp))
  change (core W n e).M.run (encodeTuple ws) = _
  unfold core
  rw [gate 0 a ha rfl]
  by_cases hA : UnitRep a n
  · rw [dite_eq_left hA,gate 1 t ht rfl]
    by_cases hT : UnitRep t n
    · rw [dite_eq_left hT,gate 3 z hz rfl]
      by_cases hZ : UnitRep z n
      · rw [dite_eq_left hZ,lim]
        by_cases hC : c<e
        · simp only [hC,decide_true,ite_true]
          let U (v : ℕ) (h : UnitRep v n) := ZMod.unitOfCoprime v h.2
          have wordU (v : ℕ) (h : UnitRep v n) : word W (U v h)=toBits W v := by
            simp [word,U,RSAHashBridge.encodeUnit,ZMod.val_natCast_of_lt h.1]
          have g := verify_run W W W n e c hn hw he hc (U a hA) (U t hT) (U z hZ)
          simp only [wordU] at g
          have r := route_run (sizes W) (verifyArg W n e) ws hs
          have r' : (route (sizes W) (verifyArg W n e)).M.run (encodeTuple ws) =
              PMF.pure (encodeTuple [toBits W n,toBits W e,toBits W a,toBits W t,toBits W c,toBits W z]) := by
            simpa [verifyArg,ws,eval] using r
          rw [followed _ _ _ _ r',g]
          have equiv : (U z hZ)^e=U t hT*(U a hA)^c ↔ (z:ZMod n)^e=(t:ZMod n)*(a:ZMod n)^c := by
            rw [←Units.val_inj];rfl
          have hv : Valid n e a t c z ↔ (U z hZ)^e=U t hT*(U a hA)^c :=
            ⟨fun h => equiv.mpr h.2.2.2.2,fun h => ⟨hA,hT,hZ,hC,equiv.mp h⟩⟩
          simp only [hv]
        · simp [reject,Valid,hC]
      · simp [hZ,Valid,reject]
    · simp [hT,Valid,reject]
  · simp [hA,Valid,reject]

theorem limbs (W : ℕ) (x : Wd) (h : FitsWord (pattern W) x) :
    ∃ a t c z : ℕ, a<2^W ∧ t<2^W ∧ c<2^W ∧ z<2^W ∧ x=packet W a t c z := by
  obtain ⟨ws,rfl,hl,hw⟩ := (match_fields ..).mp h
  obtain ⟨a,t,c,z,rfl⟩ : ∃ a t c z : Wd,ws=[a,t,c,z] := by
    rcases ws with _|⟨a,ws⟩ <;> simp_all
    rcases ws with _|⟨t,ws⟩ <;> simp_all
    rcases ws with _|⟨c,ws⟩ <;> simp_all
    rcases ws with _|⟨z,ws⟩ <;> simp_all
  have len (v : Wd) (hv : v∈[a,t,c,z]) : v.length=W := (wild W v).mp (hw v hv)
  have enc (v : Wd) (hv : v∈[a,t,c,z]) : toBits W (val v)=v := len v hv ▸ toBits_val v
  have lt (v : Wd) (hv : v∈[a,t,c,z]) : val v<2^W := len v hv ▸ val_lt v
  exact ⟨val a,val t,val c,val z,lt _ (by simp),lt _ (by simp),lt _ (by simp),lt _ (by simp),
    by simp [packet,enc _ (show a∈[a,t,c,z] by simp),enc _ (show t∈[a,t,c,z] by simp),
      enc _ (show c∈[a,t,c,z] by simp),enc _ (show z∈[a,t,c,z] by simp)]⟩

def stated (W n e : ℕ) (x : Wd) : Prop :=
  FitsWord (pattern W) x ∧
    let ds := decodeTuple 4 x
    Valid n e (val (ds[0]?.getD [])) (val (ds[1]?.getD [])) (val (ds[2]?.getD [])) (val (ds[3]?.getD []))

open Classical in
theorem run_validator (W n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^W) (he : e<2^W) (x : Wd) :
    (validator W n e).run x = PMF.pure (encodeTuple [[decide (stated W n e x)]]) := by
  classical
  rw [validator,Machine.run_andThenLin,SigmaPacket.run_packet,PMF.pure_bind]
  by_cases h : FitsWord (pattern W) x
  · rw [dite_eq_left h]
    obtain ⟨a,t,c,z,ha,ht,hc,hz,rfl⟩ := limbs W x h
    rw [core_law W n e a t c z hn hw he ha ht hc hz]
    have pack := decodeTuple_encodeTuple [toBits W a,toBits W t,toBits W c,toBits W z]
    change decodeTuple 4 (packet W a t c z) = _ at pack
    simp [stated,h,pack,ModArith.toBits_lt_val ha,ModArith.toBits_lt_val ht,ModArith.toBits_lt_val hc,ModArith.toBits_lt_val hz]
  · have h0 : 0<2^W := by positivity
    rw [dite_eq_right h,core_law W n e 0 0 0 0 hn hw he h0 h0 h0 h0]
    have ng : ¬Nat.Coprime 0 n := by simp;omega
    simp [stated,h,Valid,ng]

end Foundations.GQChecked
