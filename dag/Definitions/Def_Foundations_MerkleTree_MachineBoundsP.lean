import Definitions.Def_Foundations_MerkleTree_LoopBoundsP
import Definitions.Def_Foundations_MerkleTree_PostP
/-! # Uniform costs of the tree hash, proof and collision-finding machines -/
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace Foundations.MerkleTree.MTU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTS MTL MTQ MTI MTP MerkleBounds GGMHM
open MerkleDamgard.MDL (P2 descLen_toMachineT time_toMachineT_le)
open MerkleDamgard.MDU (descPoly)
theorem hz : Poly z (fun i => z i+1) := linear fun _ => le_rfl
theorem outBoundP : Poly z (fun i => outBound i.q) := by
  unfold outBound
  repeat' first | with_reducible apply const | with_reducible exact digestB | with_reducible exact leavesB | with_reducible exact itemB | with_reducible exact depthB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem fin2Bound : Poly z (fun i => fin2B i.q) := by
  unfold fin2B outB
  repeat' first | with_reducible apply const | with_reducible exact wmB | with_reducible exact opsB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem nPHbound : Poly z (fun i => nPH i.q i.sb 0) := by
  unfold nPH TB
  repeat' first | with_reducible apply const | with_reducible exact adsB | with_reducible exact leavesB | with_reducible exact wmB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem nPPbound : Poly z (fun i => nPP i.q i.sb 0) := by
  unfold nPP TB
  repeat' first | with_reducible apply const | with_reducible exact adsB | with_reducible exact leavesB | with_reducible exact wmB | with_reducible exact itemB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem capBound : Poly z (fun i => MTP.cap i.q) := by
  unfold MTP.cap
  repeat' first | with_reducible apply const | with_reducible exact outBoundP | with_reducible exact tabBound | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem kapQbound : Poly z (fun i => stBQ i.q i.k+tabB i.q+16) := by
  unfold stBQ stB
  repeat' first | with_reducible apply const | with_reducible exact tabBound | with_reducible exact hpwB | with_reducible exact wmB | with_reducible exact opsB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem loopI_bound {X : Param → ℕ} (hx : Poly z X) : ∃ C : Param → ℕ, Poly z C ∧
    ∀ (i : Param) (Mh : Machine) (T c : ℕ), Mh.cost ≤ c → T ≤ c → (loopI i.q i.k Mh T (X i)).cost ≤ C i*c^10 := by
  let κ (i : Param) := stBI i.q i.k (X i)+xBI i.q (X i) 0+16
  have hk : Poly z κ := by
    unfold κ stBI xBI stB TB
    repeat' first | with_reducible apply const | with_reducible exact hx | with_reducible exact hpwB | with_reducible exact wmB | with_reducible exact treeB | with_reducible exact leavesB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  obtain ⟨K,D,H⟩ := loop_uniform hk (treeB.add (const 1))
  refine ⟨_,(const K).mul (hz.pow D),fun i Mh T c hMc hTc => ?_⟩
  have ht := (MLoop.time_le_cost Mh).trans hMc
  have h1 := xBI_eq i.q (X i) T
  have h2 : 16*c ≤ κ i*c := Nat.mul_le_mul_right _ (by dsimp [κ]; omega)
  have he : κ i*(c+1) = κ i*c+κ i := by ring
  apply H i Mh c _ _ _ hMc <;> dsimp only [κ] at h2 he ⊢ <;> omega

theorem loopQ_bound : ∃ C : Param → ℕ, Poly z C ∧
    ∀ (i : Param) (Mh : Machine) (T c : ℕ), Mh.cost ≤ c → T ≤ c → (loopQ i.q i.k Mh T).cost ≤ C i*c^10 := by
  obtain ⟨K,D,H⟩ := loop_uniform kapQbound (opsB.add (const 1))
  refine ⟨_,(const K).mul (hz.pow D),fun i Mh T c hMc hTc => ?_⟩
  let κ := stBQ i.q i.k+tabB i.q+16
  have ht := (MLoop.time_le_cost Mh).trans hMc
  have h2 : 16*c ≤ κ*c := Nat.mul_le_mul_right _ (by dsimp [κ]; omega)
  have he : κ*(c+1) = κ*c+κ := by ring
  apply H i Mh c _ _ _ hMc <;> simp only [nRB,nQB,xB] <;> dsimp only [κ] at h2 he <;> omega

theorem prepBoundP {p : Param → XProg 17} {n : Param → ℕ} (hp : Cert z p) (hn : Poly z n) :
    ∃ C : Param → ℕ, Poly z C ∧ ∀ i T c, 1 ≤ c → T ≤ c →
    ((p i).toMachineT 0 9 (n i+2*T)).cost ≤ C i*c^2 := by
  obtain ⟨a,b,ha,hb,hs,H⟩ := hp
  have hbnd := (const 4).mul ((((ha.add ((const 2).mul hb)).add (const 4)).mul
    ((hn.add (const 4)).pow 2)).add (descPoly hs))
  refine ⟨_,hbnd,fun i T c hc ht => ?_⟩
  have hh := MerkleDamgard.MDQ.cost_toMachineT_le (H i) 0 9 (n i+2*T) (n i+4) c (by nlinarith)
  have e : (c+1)^2 ≤ 4*c^2 := by nlinarith
  refine hh.trans ?_
  calc _ ≤ _ * (4*c^2) := Nat.mul_le_mul_left _ e
       _ = _ := by ring

theorem finBound {X : Param → ℕ} (hX : Poly z X) : Poly z (fun i => outB (X i) (wmQ i.q) (nT i.q)) := by
  unfold outB
  repeat' first | with_reducible apply const | with_reducible exact hX | with_reducible exact wmB | with_reducible exact treeB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem hCost : ∃ C : Param → ℕ, Poly z C ∧ ∀ (i : Param) (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
    (hMP i.q i.k i.sb Mh T).cost ≤ C i*c^12 := by
  obtain ⟨a,ha,A⟩ := prepBoundP prepHCert nPHbound
  obtain ⟨b,hb,B⟩ := loopI_bound (const 0)
  have hn := finBound (const 0)
  have hf := ((const KM).mul ((((const 33).mul hn).add (const 44)).pow 2)).of_le (fun i => cost_finHMP _)
  refine ⟨_,((const 500000).mul ha).mul (((const 500000).mul hb).mul hf),fun i Mh T c hc hm ht => ?_⟩
  have hp := A i T c hc ht; rw [← nPH_eq] at hp
  have hl := B i Mh T c hm ht
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  calc _ ≤ 500000*(a i*c^2)*(500000*(b i*c^10)*_) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
          ((Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)))
       _ = _ := by ring

theorem pCost : ∃ C : Param → ℕ, Poly z C ∧ ∀ (i : Param) (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
    (pMP i.q i.k i.sb Mh T).cost ≤ C i*c^12 := by
  obtain ⟨a,ha,A⟩ := prepBoundP prepPCert nPPbound
  obtain ⟨b,hb,B⟩ := loopI_bound leavesB
  have hn := finBound leavesB
  let n (i : Param) := outB (2^i.q.depth) (wmQ i.q) (nT i.q)
  have hf : Poly z (fun i => (finPMP i.q.depth (nT i.q) (n i)).cost) := by
    apply Poly.of_le _ (fun i => cost_finPMP i.q.depth (nT i.q) (n i))
    unfold readCost
    repeat' first | with_reducible apply const | with_reducible exact hn | with_reducible exact treeB | with_reducible exact leavesB | with_reducible exact depthB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  refine ⟨_,((const 500000).mul ha).mul (((const 500000).mul hb).mul hf),fun i Mh T c hc hm ht => ?_⟩
  have hp := A i T c hc ht; rw [← nPP_eq] at hp
  have hl := B i Mh T c hm ht
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  calc _ ≤ 500000*(a i*c^2)*(500000*(b i*c^10)*_) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
          ((Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)))
       _ = _ := by ring

theorem setupCost : Poly z (fun i => (setMT i.q i.k i.sb).cost) := by
  let p (i : Param) : Prog 17 := putW 9 (encodeTuple [hPw i.q i.k])
  have hc : Poly z (fun i => (p i).pcount) := by
    simpa [p,pcount_putW,encodeTuple_single,Prog.length_frame,Nat.add_assoc] using
      (((const 2).mul hpwB).add (const 2))
  obtain ⟨a,b,ha,hb,hs,h⟩ := leaf (z := z) (p := p) (fun _ => loopFree_putW ..) hc
  have hn : Poly z (fun i => (encodeTuple [adsPw i.q i.sb]).length+1) := by
    simpa [encodeTuple_single,Prog.length_frame,Nat.add_assoc] using (((const 2).mul adsB).add (const 2))
  apply ((((ha.add ((const 2).mul hb)).add (const 4)).mul (hn.pow 2)).add (descPoly hs)).of_le
  intro i
  unfold setMT Machine.cost
  rw [descLen_toMachineT]
  exact Nat.add_le_add_right (time_toMachineT_le (h i) 0 9 _) _

end Foundations.MerkleTree.MTU
