import Definitions.Def_Foundations_HORSTManyPaths
import Definitions.Def_Foundations_SigmaOrClosedChoice

/-! # Raw HORST authentication paths from public leaf images
A planted inversion challenge supplies a leaf image with no known preimage.
The public-tree machine passes one-digest leaves through unchanged and invokes
the compression machine on two-digest internal nodes. The runtime selector
is the continuation bit in the framed payload at the leaf-width boundary. -/
namespace Foundations.HORSTPublicTree
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib MerkleTree MerkleTree.MTI MerkleTree.MTQ
open MerkleTree.MTS HORST HORSTPathMachine RSAHashWires RSAHashStages
abbrev W := List Bool
def marker (pw K t : ℕ) := 2*pw+1+(2*K+1)+2*t
theorem frameBit (v : W) (i : ℕ) (hi : i≤v.length) :
    (MultiTapeTM.frame v)[2*i]?=some (decide (i<v.length)) := by
  induction i generalizing v with
  | zero => cases v <;> rfl
  | succ i ih =>
    cases v with
    | nil => simp at hi
    | cons a vs => simpa [SigabaNeo.Tape.Prog.frame_cons,Nat.mul_succ,Nat.add_assoc] using ih vs (by simpa using hi)
theorem tagBit (pw key z : W) (t : ℕ) (h : t≤z.length) :
    (encodeTuple [pw,key,z])[marker pw.length key.length t]?=some (decide (t<z.length)) := by
  rw [encodeTuple_cons,encodeTuple_cons,encodeTuple_single]
  simp only [marker,List.getElem?_append_right (show (MultiTapeTM.frame pw).length≤2*pw.length+1+(2*key.length+1)+2*t by rw [length_frame];omega),length_frame,
    show 2*pw.length+1+(2*key.length+1)+2*t-(2*pw.length+1)=2*key.length+1+2*t by omega,
    List.getElem?_append_right (show (MultiTapeTM.frame key).length≤2*key.length+1+2*t by rw [length_frame];omega),
    show 2*key.length+1+2*t-(2*key.length+1)=2*t by omega,frameBit z t h]

def virt (t : ℕ) (f : W → W) (z : W) := if z.length=t then z else f z
noncomputable def adapter (pw src : W) (K t : ℕ) (H : Machine) :=
  let ks:=[pw.length,K,2*t]
  let branch:=(route ks (tuple [.literal src,.reg 1,.reg 2])).M.andThenLin H
  (SigmaOrClosedChoice.choose (marker pw.length K t) (bytes ks) (bytes [pw.length,K,t]) branch
    (route [pw.length,K,t] (tuple [.reg 2])).M).M

theorem adapt (pw src key : W) (t : ℕ) (H : Machine) (f : W → W) (ht : 0<t)
    (call : ∀ z : W,z.length=2*t → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (z : W) (hz : z.length=t ∨ z.length=2*t) :
    (adapter pw src key.length t H).run (encodeTuple [pw,key,z])=PMF.pure (MultiTapeTM.frame (virt t f z)) := by
  rcases hz with leaf|inner
  · rw [adapter,SigmaOrClosedChoice.run _ _ _ _ _ _ false (by rw [enc_len];simp [leaf])
      (by simpa [leaf] using tagBit pw key z t (by omega)),if_neg (by decide),route_run _ _ _ (by simp [leaf])]
    simp [eval_tuple,eval,virt,leaf,encodeTuple_single]
  · rw [adapter,SigmaOrClosedChoice.run _ _ _ _ _ _ true (by rw [enc_len];simp [inner])
      (by simpa [show t<z.length by omega] using tagBit pw key z t (by omega)),if_pos rfl,
      Machine.run_andThenLin,route_run _ _ _ (by simp [inner]),PMF.pure_bind]
    simpa [virt,show z.length≠t by omega,eval_tuple,eval] using call z inner

theorem treeWidth (t : ℕ) (f : W → W) (hf : ∀ v : W,v.length=2*t → (f v).length=t) :
    ∀ d (ys : Index d → W),(∀ j,(ys j).length=t) → (tree (node f) d ys).length=t
  | 0,ys,h => h _
  | d+1,ys,h => by
    apply hf;rw [List.length_append,treeWidth t f hf d _ (fun j => h (Fin.cons false j)),
      treeWidth t f hf d _ (fun j => h (Fin.cons true j))];omega

theorem rootView (t : ℕ) (ht : 0<t) (f : W → W) (hf : ∀ v : W,v.length=2*t → (f v).length=t) :
    ∀ d (ys : Index d → W),(∀ j,(ys j).length=t) →
      root (virt t f) d (leaves d ys)=tree (node f) d ys
  | 0,ys,h => by simp [root,leaves,tree,virt,h]
  | d+1,ys,h => by
    rw [root,(halves d ys).1,(halves d ys).2,rootView t ht f hf d _ (fun j => h (Fin.cons false j)),
      rootView t ht f hf d _ (fun j => h (Fin.cons true j))]
    have len {b : Bool} := treeWidth t f hf d (fun j => ys (Fin.cons b j)) (fun j => h _)
    simp [virt,tree,node,len,Nat.ne_of_gt ht]

theorem pathView (t : ℕ) (ht : 0<t) (f : W → W) (hf : ∀ v : W,v.length=2*t → (f v).length=t) :
    ∀ d (ys : Index d → W) (i : Index d),(∀ j,(ys j).length=t) →
      path (virt t f) d (leaves d ys) (slot d i)=(siblings (node f) d ys i).reverse
  | 0,_,_,_ => rfl
  | d+1,ys,i,h => by
    have lt:=small d (Fin.tail i)
    have a (b : Bool) :=rootView t ht f hf d (fun j => ys (Fin.cons b j)) (fun j => h _)
    have e (b : Bool) :=pathView t ht f hf d (fun j => ys (Fin.cons b j)) (Fin.tail i) (fun j => h _)
    cases bit : i 0 <;> simp [path,slot,bit,lt,(halves d ys).1,(halves d ys).2,a,e,siblings,Function.comp_def]

def params (q : MerkleTree.Params) := { q with itemLen:=q.digestLen }
noncomputable def rootM (q : MerkleTree.Params) (k b K : ℕ) (src : W) (H : Machine) :=
  MTP.hMP (params q) k b (adapter (hPw (params q) k) src K q.digestLen H) K
noncomputable def pathM (q : MerkleTree.Params) (k b K : ℕ) (src : W) (H : Machine) :=
  MTP.pMP (params q) k b (adapter (hPw (params q) k) src K q.digestLen H) K
theorem publicPaths (q : MerkleTree.Params) (k b : ℕ) (src key : W) (H : Machine) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ v : W,v.length=2*q.digestLen → (f v).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (ys : Index q.depth → W) (width : ∀ j,(ys j).length=q.digestLen) (i : Index q.depth) :
    let T:=leaves q.depth ys
    let pw:=adsPw (params q) b
    (rootM q k b key.length src H).run (encodeTuple [pw,key,encodeTuple T])=
        PMF.pure (encodeTuple [tree (node f) q.depth ys]) ∧
      (pathM q k b key.length src H).run (encodeTuple [pw,key,unary (slot q.depth i+1),[],encodeTuple T])=
        PMF.pure (encodeTuple [encodeTuple (siblings (node f) q.depth ys i).reverse]) := by
  dsimp only
  have valid (z : W) (h : okL (params q).itemLen (params q).digestLen z=true) :
      z.length=q.digestLen ∨ z.length=2*q.digestLen := by exact of_decide_eq_true h
  have comp (z : W) (h : okL (params q).itemLen (params q).digestLen z=true) :=
    adapt (hPw (params q) k) src key q.digestLen H f ht call z (valid z h)
  have good (z : W) (h : okL (params q).itemLen (params q).digestLen z=true) :
      (virt q.digestLen f z).length=(params q).digestLen := by
    rcases valid z h with h|h
    · simp [virt,h,params]
    · simp [virt,show z.length≠q.digestLen by omega,params,hf z h]
  have data : ∀ v∈leaves q.depth ys,v.length=(params q).itemLen := by
    intro v hv;obtain ⟨j,rfl⟩:=membership _ _ _ hv;exact width j
  have raw (z : W) (h : okL (params q).itemLen (params q).digestLen z=true) (r : W)
      (hr : r∈((adapter (hPw (params q) k) src key.length q.digestLen H).run (encodeTuple [hPw (params q) k,key,z])).support) :
      r=MultiTapeTM.frame (virt q.digestLen f z) := by rw [comp z h,PMF.mem_support_pure_iff] at hr;exact hr
  have hr:=MTP.run_hMP (params q) k b _ _ key _ raw good le_rfl (leaves q.depth ys) (count ..) data
  have hs:=MTP.run_pMP (params q) k b _ _ key _ raw good le_rfl (leaves q.depth ys) (count ..) data
    (slot q.depth i+1) (by omega) (show slot q.depth i+1≤2^q.depth by have :=small q.depth i;omega)
    [] (by simp)
  change _ = PMF.pure (encodeTuple [root (virt q.digestLen f) q.depth (leaves q.depth ys)]) at hr
  change _ = PMF.pure (encodeTuple [encodeTuple (path (virt q.digestLen f) q.depth (leaves q.depth ys) (slot q.depth i+1-1))]) at hs
  rw [rootView _ ht f hf _ _ width] at hr
  rw [Nat.add_sub_cancel,pathView _ ht f hf _ _ _ width] at hs
  exact ⟨hr,hs⟩
end Foundations.HORSTPublicTree
