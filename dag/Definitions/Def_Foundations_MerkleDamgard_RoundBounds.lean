import Definitions.Def_Foundations_MerkleTree_LoopSize
import Definitions.Def_Foundations_Merkle_ProgramBounds
import Definitions.Def_Foundations_MerkleDamgard_PostP
import Definitions.Def_Foundations_MerkleDamgard_ScanCostP


/-! # Polynomial certificates for the single-chain and two-chain round programs -/
namespace Foundations.MerkleDamgard.MDU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MDL MDQ MerkleBounds

structure Param where
  q : Params
  k : ℕ
  sb : ℕ
  valid : q.Valid

def z (i : Param) := i.q.blockLen+i.q.chainLen+i.q.lenBits+i.q.maxLen+i.k+i.sb

theorem blockB : Poly z (fun i => i.q.blockLen) := linear fun i => by unfold z; omega
theorem chainB : Poly z (fun i => i.q.chainLen) := linear fun i => by unfold z; omega
theorem bitsB : Poly z (fun i => i.q.lenBits) := linear fun i => by unfold z; omega
theorem maxB : Poly z (fun i => i.q.maxLen) := linear fun i => by unfold z; omega
theorem kB : Poly z (fun i => i.k) := linear fun i => by unfold z; omega
theorem sbB : Poly z (fun i => i.sb) := linear fun i => by unfold z; omega

theorem hpwB : Poly z (fun i => (hPw i.q i.k).length) := by
  refine ⟨20,1,fun i => ?_⟩
  simp [hPw,hParams,CRHash.paramsWord,encFinset,MDL.length_encodeTuple,unary,z]
  omega

theorem mdpwB : Poly z (fun i => (mdPw i.q i.sb).length) := by
  refine ⟨20,2,fun i => ?_⟩
  let L := i.q.maxLen
  have h : (encFinset (Finset.range (L+1))).length ≤ (L+1)*(2*L+1) := by
    unfold encFinset
    have hh := MerkleTree.MTL.length_encodeTuple_le L (((Finset.range (L+1)).sort (· ≤ ·)).map unary) (by
      intro x hx; simp only [List.mem_map,Finset.mem_sort,Finset.mem_range] at hx
      obtain ⟨a,ha,rfl⟩ := hx; simp [unary]; omega)
    simpa [Finset.length_sort] using hh
  dsimp [L] at h
  simp [mdPw,mdParams,CRHash.paramsWord,MDL.length_encodeTuple,unary,z]
  ring_nf at h ⊢; omega

theorem numB : Poly z (fun i => numBlocks i.q i.q.maxLen) := by
  apply linear; intro i; unfold numBlocks z
  exact (Nat.div_le_self _ _).trans (by omega)

theorem padB : Poly z (fun i => padMax i.q) := numB.mul blockB

theorem pc_apW (i : Fin 17) (w : List Bool) : (apW i w).pcount = w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [apW,pcount,ih]; omega

theorem pc_padCh (q : Params) (r j : ℕ) (h : j+r ≤ q.maxLen+1) :
    (MDL.padCh q j r).pcount ≤ 1+r*(padMax q+q.lenBits+5) := by
  induction r generalizing j with
  | zero => simp [MDL.padCh,pcount]
  | succ r ih =>
    have hm := Nat.mul_le_mul_right q.blockLen (numBlocks_mono q (show j ≤ q.maxLen by omega))
    have hp : (padBlock q j).length ≤ padMax q+q.lenBits+1 := by
      simp [padBlock,padMax,length_binEnc]; omega
    have h' := ih (j+1) (by omega)
    simp only [MDL.padCh,pcount,pc_apW,Nat.succ_mul]; omega

theorem pc_moveT (a b : Fin 17) (m : ℕ) : (moveT a b m).pcount = 2*m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [moveT,pcount,ih]; omega

theorem pc_moveB (m : ℕ) : (moveB m).pcount = 2*m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [moveB,pcount,ih]; omega

theorem initCert : Cert z (fun i => initB i.q) := by
  unfold initB
  apply leaf
  · intro i; exact ⟨loopFree_putW ..,loopFree_padP _⟩
  apply ((((chainB.add (const 6)).add ((maxB.add (const 1)).mul
    ((padB.add bitsB).add (const 5)))))).of_le
  intro i
  have h := pc_padCh i.q (i.q.maxLen+1) 0 (by omega)
  simp only [pcount,pcount_putW,padP,i.valid.2.2.1]
  omega

theorem switchCert : Cert z (fun i => doSw i.q) := by
  unfold doSw
  apply leaf
  · intro i; exact ⟨trivial,trivial,loopFree_putW ..,trivial,trivial⟩
  apply (chainB.add (const 10)).of_le
  intro i; simp [pcount,pcount_putW,i.valid.2.2.1]; omega

theorem ivCert : Cert z (fun i => initB2 i.q) := by
  apply leaf (fun _ => loopFree_putW ..)
  simpa only [pcount_putW] using
    ((chainB.add (const 2)).of_le (f := fun i => (putW (6 : Fin 17) i.q.iv).pcount)
      (fun i => by simp [pcount_putW,i.valid.2.2.1]))

theorem pwCert : Cert z (fun i => .prog (putW (10 : Fin 17) (MultiTapeTM.frame (hPw i.q i.k)))) := by
  apply leaf (fun _ => loopFree_putW ..)
  apply (((const 2).mul hpwB).add (const 4)).of_le
  intro i; simp [pcount_putW]

theorem moveCert : Cert z (fun i => .prog (moveB i.q.blockLen)) := by
  apply leaf (fun _ => loopFree_moveB _)
  simpa only [pc_moveB] using ((const 2).mul blockB).add (const 1)

theorem moveTCert : Cert z (fun i => .prog (moveT 4 11 i.q.blockLen)) := by
  apply leaf (fun _ => loopFree_moveT ..)
  simpa only [pc_moveT] using ((const 2).mul blockB).add (const 1)

private theorem unfr (a b : Fin 17) (h : Function.Injective (eU a b)) :
    Cert z (fun _ => unfrX a b h) := fixed (p2_unfrX a b h)
private theorem app (a b : Fin 17) (h : Function.Injective (eA a 12)) :
    Cert z (fun _ => appFr a b h) := by
  obtain ⟨A,B,hA⟩ := p2_appFr
  exact fixed (hA a b h)
private theorem ap (a : Fin 17) (w : List Bool) :
    Cert z (fun _ => .prog (apW a w)) := fixed (p2_loopFree _ (loopFree_apW ..))
private theorem prim (p : Prim 17) : Cert z (fun _ => .prog (.prim p)) := fixed (p2_prim p)
private theorem framed (e : Fin 4 ↪ Fin 17) : Cert z (fun _ => .frame e (.prog MLoop.appP)) :=
  fixed (P2.frame e p2_appP (by decide))

theorem rCert : Cert z (fun i => rProg i.q (hPw i.q i.k)) := by
  have hP := (unfr 0 1 (by decide)).seq ((unfr 0 3 (by decide)).seq (unfr 0 4 (by decide)))
  have hR := (unfr 0 5 (by decide)).seq (Cert.bit 5 ((unfr 0 2 (by decide)).seq
    (unfr 1 6 (by decide))) (unfr 0 6 (by decide)))
  have hE := (ap 9 [false]).seq ((app 9 3 (by decide)).seq ((ap 9 [false,true,false,false]).seq (app 9 6 (by decide))))
  have hF := moveCert.seq (pwCert.seq ((app 10 3 (by decide)).seq ((prim (.copy 11 6)).seq
    ((framed ⟨eA 11 16, by decide⟩).seq ((app 10 11 (by decide)).seq
    ((app 9 10 (by decide)).seq ((app 9 3 (by decide)).seq ((app 9 4 (by decide)).seq
    ((ap 9 [true,true,false]).seq (app 9 6 (by decide)))))))))))
  exact hP.seq ((Cert.blank 0 initCert hR).seq (Cert.blank 4 hE hF))

theorem cgCert : Cert z (fun i => cgProg i.q (hPw i.q i.k)) := by
  have hP := (unfr 0 1 (by decide)).seq ((unfr 0 3 (by decide)).seq ((unfr 0 4 (by decide)).seq
    (unfr 0 15 (by decide))))
  have hR := (unfr 0 5 (by decide)).seq ((Cert.bit 5 ((unfr 1 6 (by decide)).seq
    (unfr 0 1 (by decide))) (unfr 0 6 (by decide))).seq ((unfr 0 2 (by decide)).seq
    (unfr 0 16 (by decide))))
  have hW := Cert.blank 4 (Cert.blank 15 (prim (.copy 0 0)) switchCert) (prim (.copy 0 0))
  have hE := (ap 9 [false]).seq ((app 9 3 (by decide)).seq ((app 9 4 (by decide)).seq ((app 9 15 (by decide)).seq
    ((ap 9 [true,false,false]).seq ((app 9 6 (by decide)).seq ((app 9 2 (by decide)).seq (app 9 16 (by decide))))))))
  have hF := (prim (.copy 11 6)).seq (moveTCert.seq (pwCert.seq ((app 10 3 (by decide)).seq
    ((app 10 11 (by decide)).seq ((app 9 10 (by decide)).seq ((prim (.copy 10 11)).seq
    ((framed ⟨eA 10 2, by decide⟩).seq ((prim (.copy 2 10)).seq
    ((app 9 3 (by decide)).seq ((app 9 4 (by decide)).seq ((app 9 15 (by decide)).seq
    ((ap 9 [true,true,false]).seq ((app 9 6 (by decide)).seq ((app 9 2 (by decide)).seq (app 9 16 (by decide))))))))))))))))
  exact hP.seq ((Cert.blank 0 ivCert hR).seq (hW.seq (Cert.blank 4 hE hF)))

end Foundations.MerkleDamgard.MDU
