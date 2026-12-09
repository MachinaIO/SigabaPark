import Definitions.Def_Foundations_HORSTPathMachine

/-! # Native verification of arbitrary individual HORST openings
The native verifier encodes paths bottom up. The equivalence with HORST's
top-down sibling list holds for arbitrary alleged siblings and preimages. -/
namespace Foundations.HORSTVerifyMachine
open SigabaNeo HORSTPathMachine MerkleTree
open HORST (Index)

theorem climb (g : W → W) : ∀ d (i : Index d) (y : W) (ss : List W),ss.length=d →
    HORST.climb (node g) d i y ss=some (MerkleTree.climb g (slot d i) 0 y ss.reverse)
  | 0,_,_,[],_ => rfl
  | 0,_,_,_::_,h => by simp at h
  | _+1,_,_,[],h => by simp at h
  | d+1,i,y,s::ss,h => by
    have len : ss.length=d := by simpa using h
    have lt:=small d (Fin.tail i)
    rw [HORST.climb,climb g d _ _ _ len,Option.map_some,List.reverse_cons,MerkleTree.climb_append,
      List.length_reverse,len,Nat.zero_add]
    cases b : i 0 with
    | false => simp [slot,b,MerkleTree.climb,up,node,Nat.testBit_lt_two_pow lt]
    | true =>
      simp only [slot,b,ite_true,Bool.true_eq,reduceCtorEq]
      rw [MerkleTree.climb_congr g (2^d+slot d (Fin.tail i)) (slot d (Fin.tail i)) ss.reverse 0 y
        (fun j _ hj => by rw [List.length_reverse,len] at hj;rw [Nat.testBit_two_pow_add_gt (by omega)])]
      simp [MerkleTree.climb,up,node,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow lt]

theorem native (q : MerkleTree.Params) (k b : ℕ) (ht : 0<q.digestLen) (H : Impl CRHash.sig)
    (f : W → W → W) (hf : CompressesBy q k H f) (wd : CRHash.WellDefined (hParams q k) H)
    (key : W) (hk : key∈(CRHash.setup (hParams q k) H).support) (i : Index q.depth)
    (x y : W) (ss : List W) (len : ss.length=q.depth) (hx : x.length=q.itemLen) (hy : y.length=q.digestLen)
    (hs : ∀ s∈ss,s.length=q.digestLen) :
    ADS.verify (adsParams q b) (MTU.implementation q k b H) key (unary (slot q.depth i+1))
      x y (encodeTuple ss.reverse)=PMF.pure (decide (HORST.climb (node (f key)) q.depth i (f key x) ss=some y)) := by
  classical
  rw [(MTU.isMT_implementation q k b ht H f hf wd).2.2.2 key hk,climb _ _ _ _ _ len]
  have parse:=MerkleTree.decodeArgs_encodeTuple ss.reverse
  rw [List.length_reverse,len] at parse
  have hi := small q.depth i
  have pos : IsPosW q (unary (slot q.depth i+1)) := by simp [IsPosW,unary];omega
  have sl : (unary (slot q.depth i+1)).length=slot q.depth i+1 := by simp [unary]
  have bounds : ∀ s∈ss.reverse,s.length=q.digestLen := by simpa only [List.mem_reverse] using hs
  simp only [verifyB,parse,pos,hx,hy,bounds,true_and,sl,Nat.add_sub_cancel,Option.some.injEq]
  congr 1;congr 1;exact propext (and_iff_right bounds)

end Foundations.HORSTVerifyMachine
