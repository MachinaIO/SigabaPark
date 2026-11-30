import Definitions.Def_Foundations_MerkleDamgard_LoopBoundsP
/-! # Absolute polynomial cost of the full Merkle–Damgård collision finder -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Foundations.MerkleDamgard.MDU
open SigabaNeo SigabaNeo.Tape Cslib Turing MDL MDQ MDP MerkleBounds GGMHM

theorem outBpoly : Poly z (fun i => outBound i.q) := ((const 4).mul maxB).add (const 2)

theorem post_poly : ∃ K D : ℕ, ∀ i : Param, ∀ implh,
    (postQP i.q i.k implh).cost ≤ K*(z i+1)^D*CRHash.cost implh^13 := by
  obtain ⟨K,D,H⟩ := hash_poly
  obtain ⟨A,B,hR⟩ := p2_rdProg
  obtain ⟨C,hC⟩ := cost_decMP_uniform
  have hz : Poly z (fun i => z i+1) := linear fun _ => le_rfl
  have hd := ((const C).mul (((maxB.add bitsB).add blockB).add (const 1) |>.pow 4)).of_le
    (fun i => hC i.q)
  have hr : Poly z (fun i => rdB i.q 0) := by
    unfold rdB; exact (((const 8).mul recB).add (const (2*0))).add (const 6)
  have h1 := ((const 500000).mul ((((const 8).mul outBpoly).add (const 15921416)).mul hd)).mul
    (((const 500000).mul ((const 4).mul (((const (A+2*B+4)).mul ((hr.add (const 4)).pow 2)).add
      (const (XProg.toMachineT rdProg 0 9 0).descLen)))).mul ((const K).mul (hz.pow D)))
  obtain ⟨K',D',h⟩ := h1
  exact ⟨K',D',fun i implh =>
    (cost_postQP_of_hash i.q i.k A B hR _ (H i) implh).trans (Nat.mul_le_mul_right _ (h i))⟩

def wrapC (i : Param) :=
  250000000000 * (KM*(40*(MerkleWrapP.cap (hPw i.q i.k) (mdPw i.q i.sb) 0+2)+
    (mdPw i.q i.sb).length+20)^2) * (4*(carryBound i.q i.sb 0+6)+15921400) *
    (500000*((KM+6*3^42*65*241)*(3*outBound i.q+6)^2))

theorem wrap_poly : Poly z wrapC := by
  unfold wrapC MerkleWrapP.cap carryBound
  repeat' first | with_reducible apply const | with_reducible exact hpwB | with_reducible exact mdpwB | with_reducible exact outBpoly | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem wrap_le (i : Param) (T c : ℕ) (hc : 1 ≤ c) (ht : T ≤ c) :
    MerkleWrapP.factor (hPw i.q i.k) (mdPw i.q i.sb) T (carryBound i.q i.sb T) (outBound i.q) ≤
    wrapC i*c^3 := by
  let v := hPw i.q i.k
  let w := mdPw i.q i.sb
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
  have ht : setupTime implh ≤ c := by unfold setupTime; omega
  have h := MerkleWrapP.cost_wrap (hPw i.q i.k) (mdPw i.q i.sb) (setupTime implh)
    (carryBound i.q i.sb (setupTime implh)) (outBound i.q) (postQP i.q i.k implh) A
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  calc _ ≤ (wrapC i*c^3)*(L*(z i+1)^E*c^13) := Nat.mul_le_mul (wrap_le i _ c hc ht) (J i implh)
       _ = (wrapC i*(L*(z i+1)^E))*c^16 := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ (H i)

end Foundations.MerkleDamgard.MDU
