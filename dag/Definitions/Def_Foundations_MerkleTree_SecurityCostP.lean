import Definitions.Def_Foundations_MerkleTree_MachineBoundsP
import Definitions.Def_Foundations_Merkle_WrapperP
/-! # Uniform cost of the complete collision finder for Merkle trees -/
set_option maxHeartbeats 2000000
namespace Foundations.MerkleTree.MTU
open SigabaNeo SigabaNeo.Tape Cslib Turing MTS MTL MTQ MTP MerkleBounds GGMHM

theorem post_poly : ∃ K D : ℕ, ∀ i : Param, ∀ implh,
    (postQP i.q i.k implh).cost ≤ K*(z i+1)^D*CRHash.cost implh^13 := by
  obtain ⟨CH,hCH,HL⟩ := loopQ_bound
  obtain ⟨A,B,hR⟩ := p2_rd1
  have hdx : Poly z (fun i => KM*(outBound i.q+(tabB i.q+1+2^i.q.depth*
      (5*outBound i.q+100*(MTP.cap i.q+1)+2*nOps i.q+60))+1)^2) := by
    repeat' first | with_reducible apply const | with_reducible exact outBoundP | with_reducible exact tabBound | with_reducible exact leavesB | with_reducible exact capBound | with_reducible exact opsB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  have hd := hdx.of_le (fun i => cost_dec1MP i.q)
  have hfx : Poly z (fun i => KM*(50*(fin2B i.q+1)+(i.q.depth+1+1)*(50*(fin2B i.q+1)+20)+10)^2) := by
    repeat' first | with_reducible apply const | with_reducible exact fin2Bound | with_reducible exact depthB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  have hf := hfx.of_le (fun i => cost_fin2MP (fin2B i.q) (i.q.depth+1))
  have hcoef : Poly z (fun i => 500000*( (8*outBound i.q+15921416)*(dec1MP i.q).cost )*
    (500000*(4*((A+2*B+4)*(rdB1 i.q 0+4)^2+(XProg.toMachineT rd1 0 9 0).descLen))*
      (500000*CH i*(fin2MP (fin2B i.q) (i.q.depth+1)).cost))) := by
    unfold rdB1
    repeat' first | with_reducible apply const | with_reducible exact hd | with_reducible exact hf | with_reducible exact outBoundP | with_reducible exact tabBound | with_reducible exact hCH | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  obtain ⟨K,D,H⟩ := hcoef
  refine ⟨K,D, fun i implh => ?_⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (H i))
  let q := i.q
  let k := i.k
  set κ := rdB1 q 0 + 4
  set R1 := (A + 2 * B + 4) * κ ^ 2 + (XProg.toMachineT rd1 0 9 0).descLen
  set F1 := 8 * outBound q + 15921416
  set D2 := (fin2MP (fin2B q) (q.depth+1)).cost
  set S := implh.machine CRHash.Alg.setup
  set Mh := implh.machine CRHash.Alg.hash
  set c := CRHash.cost implh
  set T := MerkleDamgard.setupTime implh
  have hc : c = S.time + Mh.time + (S.descLen + Mh.descLen) := rfl
  have hT : T = S.time := rfl
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost (by unfold Machine.cost; omega)
  have hMc : Mh.cost ≤ c := by unfold Machine.cost; omega
  have hTc : T ≤ c := by omega
  -- the decoding stage
  have h1 : (Carry.onFirst (dec1MP q) (n1B q T)).cost ≤ F1 * (dec1MP q).cost * c := by
    have h := Carry.cost_onFirst_le (dec1MP q) (n1B q T)
    have e : Carry.onFirstFactor (n1B q T) ≤ F1 * c := by
      unfold Carry.onFirstFactor n1B
      have : (8 * outBound q + 15921408) ≤ (8 * outBound q + 15921408) * c :=
        Nat.le_mul_of_pos_right _ hc1
      simp only [F1]
      nlinarith
    calc _ ≤ Carry.onFirstFactor (n1B q T) * (dec1MP q).cost := h
      _ ≤ F1 * c * (dec1MP q).cost := Nat.mul_le_mul_right _ e
      _ = _ := by ring
  -- the reorder
  have h2 : (rdM1 q T).cost ≤ 4 * R1 * c ^ 2 := by
    have h := MerkleDamgard.MDQ.cost_toMachineT_le hR 0 9 (rdB1 q T) κ c (by
      have e : κ * (c + 1) = κ * c + κ := by ring
      have : 4 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
      simp only [κ, rdB1] at e this ⊢; omega)
    have e : (c + 1) ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    calc (rdM1 q T).cost ≤ R1 * (c + 1) ^ 2 := h
      _ ≤ R1 * (4 * c ^ 2) := Nat.mul_le_mul_left _ e
      _ = _ := by ring
  have h3 := HL i Mh T c hMc hTc
  have h4 := Machine.cost_andThenLin_le_mul (loopQ q k Mh T) (fin2MP (fin2B q) (q.depth+1))
  have h5 := Machine.cost_andThenLin_le_mul (rdM1 q T) ((loopQ q k Mh T).andThenLin (fin2MP (fin2B q) (q.depth+1)))
  have h6 := Machine.cost_andThenLin_le_mul (Carry.onFirst (dec1MP q) (n1B q T))
    ((rdM1 q T).andThenLin ((loopQ q k Mh T).andThenLin (fin2MP (fin2B q) (q.depth+1))))
  have h7 : ((loopQ q k Mh T).andThenLin (fin2MP (fin2B q) (q.depth+1))).cost ≤ 500000 * CH i * D2 * c ^ 10 := by
    calc _ ≤ 500000 * (loopQ q k Mh T).cost * (fin2MP (fin2B q) (q.depth+1)).cost := h4
      _ ≤ 500000 * (CH i * c ^ 10) * D2 := by gcongr
      _ = _ := by ring
  have h8 : ((rdM1 q T).andThenLin ((loopQ q k Mh T).andThenLin (fin2MP (fin2B q) (q.depth+1)))).cost ≤
      500000 * (4 * R1) * (500000 * CH i * D2) * c ^ 12 := by
    calc _ ≤ 500000 * (rdM1 q T).cost * ((loopQ q k Mh T).andThenLin (fin2MP (fin2B q) (q.depth+1))).cost := h5
      _ ≤ 500000 * (4 * R1 * c ^ 2) * (500000 * CH i * D2 * c ^ 10) := by gcongr
      _ = _ := by ring
  show (postMP q k Mh T).cost ≤ _
  calc (postMP q k Mh T).cost ≤ 500000 * (Carry.onFirst (dec1MP q) (n1B q T)).cost *
        ((rdM1 q T).andThenLin ((loopQ q k Mh T).andThenLin (fin2MP (fin2B q) (q.depth+1)))).cost := h6
    _ ≤ 500000 * (F1 * (dec1MP q).cost * c) *
        (500000 * (4 * R1) * (500000 * CH i * D2) * c ^ 12) := by gcongr
    _ = _ := by ring

def wrapC (i : Param) :=
  250000000000 * (KM*(40*(MerkleWrapP.cap (hPw i.q i.k) (adsPw i.q i.sb) 0+2)+
    (adsPw i.q i.sb).length+20)^2) * (4*(carryBound i.q i.sb 0+6)+15921400) *
    (500000*((KM+6*3^42*65*241)*(3*outBound i.q+6)^2))

theorem wrap_poly : Poly z wrapC := by
  unfold wrapC MerkleWrapP.cap carryBound
  repeat' first | with_reducible apply const | with_reducible exact hpwB | with_reducible exact adsB | with_reducible exact outBoundP | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem wrap_le (i : Param) (T c : ℕ) (hc : 1 ≤ c) (ht : T ≤ c) :
    MerkleWrapP.factor (hPw i.q i.k) (adsPw i.q i.sb) T (carryBound i.q i.sb T) (outBound i.q) ≤
    wrapC i*c^3 := by
  let v := hPw i.q i.k
  let w := adsPw i.q i.sb
  let a := 40*(MerkleWrapP.cap v w 0+2)+w.length+20
  let b := 4*(carryBound i.q i.sb 0+6)+15921400
  have ha : 40*MerkleWrapP.cap v w T+w.length+20 ≤ a*c := by
    have e : 40*MerkleWrapP.cap v w 0+w.length+20 ≤ (40*MerkleWrapP.cap v w 0+w.length+20)*c :=
      Nat.le_mul_of_pos_right _ hc
    dsimp [a,MerkleWrapP.cap] at *; nlinarith
  have hb : 4*carryBound i.q i.sb T+15921400 ≤ b*c := by
    have e : 4*carryBound i.q i.sb 0+15921400 ≤ (4*carryBound i.q i.sb 0+15921400)*c :=
      Nat.le_mul_of_pos_right _ hc
    dsimp [b,carryBound] at *; nlinarith
  unfold MerkleWrapP.factor
  calc _ ≤ 250000000000*(KM*(a*c)^2)*(b*c)*(500000*((KM+6*3^42*65*241)*(3*outBound i.q+6)^2)) := by
             apply Nat.mul_le_mul_right; apply Nat.mul_le_mul _ hb
             apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; exact Nat.pow_le_pow_left ha 2
       _ = _ := by unfold wrapC; dsimp only [a,b,v,w]; ring

theorem reduction_poly : ∃ K D : ℕ, ∀ i : Param, ∀ implh A,
    (wrapperP i.q i.k i.sb implh (postQP i.q i.k implh) A).cost ≤
    K*(z i+1)^D*CRHash.cost implh^16*A.cost := by
  obtain ⟨L,E,J⟩ := post_poly
  have hz : Poly z (fun i => z i+1) := linear fun _ => le_rfl
  obtain ⟨K,D,H⟩ := wrap_poly.mul ((const L).mul (hz.pow E))
  refine ⟨K,D,fun i implh A => ?_⟩
  let c := CRHash.cost implh
  have hs : c = (implh.machine CRHash.Alg.setup).time+(implh.machine CRHash.Alg.hash).time+
    ((implh.machine CRHash.Alg.setup).descLen+(implh.machine CRHash.Alg.hash).descLen) := rfl
  have hc : 1 ≤ c := (implh.machine CRHash.Alg.setup).one_le_cost.trans (by unfold Machine.cost; omega)
  have ht : MerkleDamgard.setupTime implh ≤ c := by unfold MerkleDamgard.setupTime; omega
  have h := MerkleWrapP.cost_wrap (hPw i.q i.k) (adsPw i.q i.sb) (MerkleDamgard.setupTime implh)
    (carryBound i.q i.sb (MerkleDamgard.setupTime implh)) (outBound i.q) (postQP i.q i.k implh) A
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  calc _ ≤ (wrapC i*c^3)*(L*(z i+1)^E*c^13) := Nat.mul_le_mul (wrap_le i _ c hc ht) (J i implh)
       _ = (wrapC i*(L*(z i+1)^E))*c^16 := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ (H i)

end Foundations.MerkleTree.MTU
