import Definitions.Def_Foundations_MerkleDamgard_LoopBoundsP
import Definitions.Def_Foundations_MerkleTree_PostCost
import Definitions.Def_Foundations_MerkleTree_LoopImpl
/-! # Uniform cost of the Merkle stack interpreter on public operation sequences -/
set_option maxRecDepth 4096
namespace Foundations.MerkleTree.MTU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTL MTS MTQ MTI MerkleBounds MerkleDamgard.MDL
open MerkleDamgard.MDU (rho rhoPoly LCpoly descPoly)

structure Param where
  q : Params
  k : ℕ
  sb : ℕ

def z (i : Param) := 2^i.q.depth+i.q.itemLen+i.q.digestLen+i.k+i.sb

theorem leavesB : Poly z (fun i => 2^i.q.depth) := linear fun i => by have h : 1 ≤ 2^i.q.depth := Nat.one_le_two_pow; unfold z; omega
theorem depthB : Poly z (fun i => i.q.depth) := linear fun i => by
  have := Nat.lt_two_pow_self (n := i.q.depth); unfold z; omega
theorem itemB : Poly z (fun i => i.q.itemLen) := linear fun i => by have h : 1 ≤ 2^i.q.depth := Nat.one_le_two_pow; unfold z; omega
theorem digestB : Poly z (fun i => i.q.digestLen) := linear fun i => by have h : 1 ≤ 2^i.q.depth := Nat.one_le_two_pow; unfold z; omega
theorem hpwB : Poly z (fun i => (hPw i.q i.k).length) := by
  refine ⟨30,1,fun i => ?_⟩
  let S := ({i.q.itemLen,2*i.q.digestLen} : Finset ℕ)
  have hc : S.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  have hh := length_encodeTuple_le (i.q.itemLen+2*i.q.digestLen) ((S.sort (· ≤ ·)).map unary) (by
    intro w hw; simp only [List.mem_map,Finset.mem_sort] at hw
    obtain ⟨a,ha,rfl⟩ := hw
    simp [S] at ha; rcases ha with rfl|rfl <;> simp [unary])
  rw [List.length_map,Finset.length_sort] at hh
  change (encFinset S).length ≤ _ at hh
  have H := hh.trans (Nat.mul_le_mul_right _ hc)
  change (CRHash.paramsWord ⟨i.k,S,i.q.digestLen⟩).length ≤ _
  have hp : 1 ≤ 2^i.q.depth := Nat.one_le_two_pow
  simp [CRHash.paramsWord,MerkleDamgard.MDL.length_encodeTuple,unary,z]; omega

theorem adsB : Poly z (fun i => (adsPw i.q i.sb).length) := by
  refine ⟨10,1,fun i => ?_⟩
  simp [adsPw,adsParams,ADS.paramsWord,MerkleDamgard.MDL.length_encodeTuple,unary,z]; omega

theorem treeB : Poly z (fun i => nT i.q) := by
  apply (leavesB.mul (const 2)).of_le
  intro i; simp [nT,length_opsT,pow_succ]
theorem opsB : Poly z (fun i => nOps i.q) := (const 2).mul (depthB.add (const 1))
theorem wmB : Poly z (fun i => wmQ i.q) := itemB.add ((const 2).mul digestB)
theorem tabBound : Poly z (fun i => tabB i.q) := by
  unfold tabB
  repeat' first | with_reducible apply const | exact opsB | exact wmB | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem wdB : Poly z (fun i => (Wd i.q).length) := by
  apply (((const 4).mul treeB).add (const 2)).of_le
  intro i; simp [Wd,nT,encodeTuple_cons,encodeTuple_nil,Prog.length_frame,length_opsW]; omega

private theorem unfr (a b : Fin 17) (h : Function.Injective (eU a b)) :
    Cert z (fun _ => unfrX a b h) := fixed (p2_unfrX a b h)
private theorem app (a b : Fin 17) (h : Function.Injective (eA a 12)) :
    Cert z (fun _ => appFr a b h) := by
  obtain ⟨A,B,H⟩ := p2_appFr; exact fixed (H a b h)
private theorem appR' (a b : Fin 17) (h : Function.Injective (eA a b)) :
    Cert z (fun _ => appR a b h) := fixed (p2_appR a b h)
private theorem prim (p : Prim 17) : Cert z (fun _ => .prog (.prim p)) := fixed (p2_prim p)
private theorem word {w : Param → List Bool} (hw : Poly z (fun i => (w i).length)) :
    Cert z (fun i => .prog (putW 10 (w i))) := by
  apply leaf (fun _ => loopFree_putW ..)
  simpa only [pcount_putW] using hw.add (const 1)

theorem roundCert : Cert z (fun i => tR (hPw i.q i.k)) := by
  have fw : Cert z (fun i => .prog (putW 10 (MultiTapeTM.frame (hPw i.q i.k)))) :=
    word (by simpa only [Prog.length_frame] using ((const 2).mul hpwB).add (const 1))
  have hP := (unfr 0 1 (by decide)).seq ((unfr 0 3 (by decide)).seq ((unfr 0 4 (by decide)).seq
    ((unfr 0 5 (by decide)).seq ((unfr 0 6 (by decide)).seq (unfr 0 15 (by decide))))))
  have hPu := (unfr 0 16 (by decide)).seq ((unfr 0 2 (by decide)).seq ((appR' 2 1 (by decide)).seq
    ((appR' 1 5 (by decide)).seq (prim (.copy 5 1)))))
  have hT := prim (.tail 6)
  have hL := unfr 4 11 (by decide)
  have hM := (unfr 5 10 (by decide)).seq ((unfr 5 11 (by decide)).seq ((appR' 11 10 (by decide)).seq
    (prim (.clear 10))))
  have hS0 := (unfr 5 11 (by decide)).seq (unfr 4 11 (by decide))
  have hS1 := (unfr 4 11 (by decide)).seq (unfr 5 11 (by decide))
  have hO := Cert.bit 6 (hT.seq (Cert.bit 6 (hT.seq hS1) (hT.seq hS0)))
    (hT.seq (Cert.bit 6 (hT.seq hM) (hT.seq hL)))
  have hAc := (app 16 11 (by decide)).seq (fw.seq ((app 10 3 (by decide)).seq (app 10 11 (by decide))))
  have hW := (app 9 10 (by decide)).seq ((app 9 3 (by decide)).seq ((app 9 4 (by decide)).seq
    ((app 9 5 (by decide)).seq ((app 9 6 (by decide)).seq ((app 9 15 (by decide)).seq
    ((app 9 16 (by decide)).seq (app 9 2 (by decide))))))))
  have hK := prim (.copy 0 0)
  exact hP.seq ((Cert.blank 0 hK hPu).seq
    ((Cert.blank 6 hK (hO.seq hAc)).seq hW))

theorem tailCert : Cert z (fun i => pTail (Wd i.q)) :=
  (app 9 3 (by decide)).seq ((app 9 3 (by decide)).seq ((app 9 4 (by decide)).seq
    ((word wdB).seq ((appR' 9 10 (by decide)).seq (app 9 15 (by decide))))))
theorem prepHCert : Cert z (fun i => progH (Wd i.q)) :=
  (unfr 0 1 (by decide)).seq ((unfr 0 3 (by decide)).seq ((unfr 0 4 (by decide)).seq tailCert))
theorem prepPCert : Cert z (fun i => progP (Wd i.q)) :=
  (unfr 0 1 (by decide)).seq ((unfr 0 3 (by decide)).seq ((unfr 0 15 (by decide)).seq
    ((unfr 0 1 (by decide)).seq ((unfr 0 4 (by decide)).seq tailCert))))

theorem loop_cost (pwh : List Bool) (κ K A B A' B' : ℕ) (hPR : P2 (tR pwh) A B) (hPQ : P2 tQ A' B') :
    ∀ (Mh : Machine) (c NR NQ N : ℕ), Mh.cost ≤ c → NR+1 ≤ κ*(c+1) → NQ+1 ≤ κ*(c+1) → N ≤ κ*(c+1) →
    (loopM Mh pwh NR NQ N K).cost ≤ 16*LC (rho A B A' B' κ (tR pwh) tQ) K*c^10 := by
  set R0 := XProg.toMachineT (tR pwh) 0 9 0
  set Q0 := XProg.toMachineT tQ 0 9 0
  set ρ := (A + 2 * B + 4) * κ ^ 2 + (A' + 2 * B' + 4) * κ ^ 2 + κ + 17 + R0.states + Q0.states +
    R0.descLen + Q0.descLen
  intro Mh c NR NQ N hMc hnR hnQ hN
  change _ ≤ 16*LC ρ K*c^10
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost hMc
  set X := (c + 1) ^ 2
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hcX : c + 1 ≤ X := Nat.le_self_pow (by norm_num) _
  have hN' : N ≤ ρ * X := by
    have h2 : κ * (c + 1) ≤ κ * X := Nat.mul_le_mul_left _ hcX
    have h3 : κ * X ≤ ρ * X := Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    omega
  have hRt : (MTL.rM pwh NR).time ≤ ρ * X := by
    have h := time_toMachineT_le hPR 0 9 NR
    have h2 : (NR + 1) ^ 2 ≤ κ ^ 2 * X := by
      calc _ ≤ (κ * (c + 1)) ^ 2 := Nat.pow_le_pow_left hnR 2
        _ = κ ^ 2 * X := by ring
    have h3 := Nat.mul_le_mul_left (A + 2 * B + 4) h2
    have h4 : (A + 2 * B + 4) * (κ ^ 2 * X) ≤ ρ * X := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    exact h.trans (h3.trans h4)
  have hQt : (MTL.qM NQ).time ≤ ρ * X := by
    have h := time_toMachineT_le hPQ 0 9 NQ
    have h2 : (NQ + 1) ^ 2 ≤ κ ^ 2 * X := by
      calc _ ≤ (κ * (c + 1)) ^ 2 := Nat.pow_le_pow_left hnQ 2
        _ = κ ^ 2 * X := by ring
    have h3 := Nat.mul_le_mul_left (A' + 2 * B' + 4) h2
    have h4 : (A' + 2 * B' + 4) * (κ ^ 2 * X) ≤ ρ * X := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    exact h.trans (h3.trans h4)
  have r1 : 17 ≤ ρ := by simp only [ρ]; omega
  have r2 : R0.states ≤ ρ := by simp only [ρ]; omega
  have r3 : Q0.states ≤ ρ := by simp only [ρ]; omega
  have r4 : R0.descLen ≤ ρ := by simp only [ρ]; omega
  have r5 : Q0.descLen ≤ ρ := by simp only [ρ]; omega
  have hloop := loopC_le (MTL.rM pwh NR) (MTL.qM NQ) N K ρ X hX hRt hQt hN'
    (by rw [MTL.rM, tapes_toMachineT]; exact r1) (by rw [MTL.qM, tapes_toMachineT]; exact r1)
    (by rw [MTL.rM, states_toMachineT']; exact r2) (by rw [MTL.qM, states_toMachineT']; exact r3)
    (by rw [MTL.rM, descLen_toMachineT]; exact r4) (by rw [MTL.qM, descLen_toMachineT]; exact r5)
  have hH := MLoop.cost_loopMachine_le_pow Mh (MTL.rM pwh NR) (MTL.qM NQ) N K
  have hX2 : X ^ 2 ≤ 16 * c ^ 4 := by
    have : c + 1 ≤ 2 * c := by omega
    calc X ^ 2 = (c + 1) ^ 4 := by ring
      _ ≤ (2 * c) ^ 4 := Nat.pow_le_pow_left this 4
      _ = 16 * c ^ 4 := by ring
  calc (loopM Mh pwh NR NQ N K).cost ≤ MLoop.loopC (MTL.rM pwh NR) (MTL.qM NQ) N K * Mh.cost ^ 6 := hH
    _ ≤ (LC ρ K * X ^ 2) * c ^ 6 := Nat.mul_le_mul hloop (Nat.pow_le_pow_left hMc 6)
    _ ≤ (LC ρ K * (16 * c ^ 4)) * c ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX2)
    _ = 16 * LC ρ K * c ^ 10 := by ring

theorem loop_uniform {κ K : Param → ℕ} (hk : Poly z κ) (hn : Poly z K) :
    ∃ C D : ℕ, ∀ i : Param, ∀ (Mh : Machine) (c NR NQ N : ℕ), Mh.cost ≤ c →
    NR+1 ≤ κ i*(c+1) → NQ+1 ≤ κ i*(c+1) → N ≤ κ i*(c+1) →
    (loopM Mh (hPw i.q i.k) NR NQ N (K i)).cost ≤ C*(z i+1)^D*c^10 := by
  obtain ⟨a,b,ha,hb,hs,H⟩ := roundCert
  obtain ⟨a',b',J⟩ := p2_tQ
  have hρ := rhoPoly ha hb (const a') (const b') hk hs (const tQ.size)
  obtain ⟨C,D,h⟩ := (const 16).mul (LCpoly hρ hn)
  exact ⟨C,D,fun i Mh c NR NQ N h1 h2 h3 h4 =>
    (loop_cost _ _ _ _ _ _ _ (H i) J Mh c NR NQ N h1 h2 h3 h4).trans (Nat.mul_le_mul_right _ (h i))⟩

end Foundations.MerkleTree.MTU
