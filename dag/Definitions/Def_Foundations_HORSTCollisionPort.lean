import Definitions.Def_Foundations_HORSTVerifyMachine
import Definitions.Def_Foundations_MerkleTree_TransferP
import Definitions.Def_Foundations_MerkleTree_PostP

/-! # Extracting an actual hash collision from two accepting HORST paths
For two distinct leaf preimages at one index, turn their top-down openings
into the raw double-opening input of the native Merkle collision machine.
The output contains unequal, legal hash inputs with equal hash values. -/
namespace Foundations.HORSTCollisionPort
open SigabaNeo MerkleTree HORSTPathMachine
open HORST (Index)

def input (q : Params) (i : Index q.depth) (root x x' : W) (ss ss' : List W) :=
  encodeTuple [root,unary (slot q.depth i+1),x,encodeTuple ss.reverse,x',encodeTuple ss'.reverse]

theorem collision (q : Params) (k : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support) (i : Index q.depth)
    (y x x' : W) (ss ss' : List W) (hy : y.length=q.digestLen)
    (hx : x.length=q.itemLen) (hx' : x'.length=q.itemLen) (ne : x≠x')
    (len : ss.length=q.depth) (len' : ss'.length=q.depth)
    (hs : ∀ s∈ss,s.length=q.digestLen) (hs' : ∀ s∈ss',s.length=q.digestLen)
    (ok : HORST.climb (node (f key)) q.depth i (f key x) ss=some y)
    (ok' : HORST.climb (node (f key)) q.depth i (f key x') ss'=some y) :
    ∃ u v : W,(MTP.postQP q k H).run (encodeTuple [input q i y x x' ss ss',key])=PMF.pure (encodeTuple [u,v]) ∧
      u≠v ∧ (u.length=q.itemLen ∨ u.length=2*q.digestLen) ∧
      (v.length=q.itemLen ∨ v.length=2*q.digestLen) ∧ f key u=f key v := by
  have v1:=HORSTVerifyMachine.climb (f key) _ i (f key x) ss len
  have v2:=HORSTVerifyMachine.climb (f key) _ i (f key x') ss' len'
  have roots := Option.some.inj (v1.symm.trans (ok.trans (ok'.symm.trans v2)))
  have a : ∀ z∈ss.reverse,z.length=q.digestLen := by simpa using hs
  have a' : ∀ z∈ss'.reverse,z.length=q.digestLen := by simpa using hs'
  obtain ⟨u,v,out,ne',wu,wv,same⟩:=MTU.Transfer.extractSpec q (f key)
    (MTQ.length_f_of_wd q k H f hf wd key hk) _ _ _ _ _ hx hx' ne (by simp [len,len']) a a' roots
  have pos : IsPosW q (unary (slot q.depth i+1)) := by have :=small _ i;simp [IsPosW,unary];omega
  have form : WellFormed q y (unary (slot q.depth i+1)) x x' ss.reverse ss'.reverse :=
    ⟨hy,pos,hx,hx',a,a'⟩
  have wire : post q (f key) (input q i y x x' ss ss')=encodeTuple [u,v] := by
    have p:=MerkleTree.decodeArgs_encodeTuple ss.reverse
    have p':=MerkleTree.decodeArgs_encodeTuple ss'.reverse
    rw [List.length_reverse,len] at p
    rw [List.length_reverse,len'] at p'
    have six : decodeArgs 6 (input q i y x x' ss ss')=some [y,unary (slot q.depth i+1),x,encodeTuple ss.reverse,x',encodeTuple ss'.reverse] :=
      CPACipher.decodeArgs_encodeTuple [y,unary (slot q.depth i+1),x,encodeTuple ss.reverse,x',encodeTuple ss'.reverse]
    simp only [post,six,p,p',form,ite_true]
    simp [unary,out]
  have bound : (input q i y x x' ss ss').length≤outBound q := by
    by_contra! h
    rw [post_eq_nil_of_long _ _ _ h] at wire
    have hlen:=congrArg List.length wire
    simp [SigabaNeo.Tape.Prog.encodeTuple_cons] at hlen;omega
  exact ⟨u,v,(MTP.postSpecB_postQP q k ht H f hf wd key hk _ bound).trans (congrArg PMF.pure wire),ne',wu,wv,same⟩
end Foundations.HORSTCollisionPort
