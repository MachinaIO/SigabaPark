import Definitions.Def_Foundations_GeneralLamportVerify
import Definitions.Def_Foundations_GeneralLamportCost
import Definitions.Def_Foundations_LamportUniform

/-! The verifier's bound includes its malformed-input guard, both public
format conversions, the encoder, and the full fixed-width Lamport verifier. -/
set_option maxHeartbeats 300000
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open Yao.PrepWriter Cascade.PacketRoute

namespace VerifyPack
theorem zeros_bound (v : W) (off n : ℕ) :
    (zeros v off n).bound ≤ (n+1)*(off+n+v.length+10) := by
  induction n generalizing off with
  | zero => simp [zeros,lit]
  | succ n ih =>
    have h := ih (off+1)
    rw [show off+1+n=off+(n+1) by omega] at h
    simp only [zeros,cat,test,lit,List.length_nil,Nat.zero_add]
    rw [Nat.succ_mul (n+1)]
    omega

theorem picks_bound (w off n : ℕ) :
    (picks w off n).bound ≤ (n+1)*(4*(off+n+7)*(2*w+1)+off+n+25) := by
  induction n generalizing off with
  | zero => simp [picks,lit]
  | succ n ih =>
    have h := ih (off+1)
    rw [show off+1+n=off+(n+1) by omega] at h
    simp only [picks,cat,test,slice,lit,List.length_nil]
    rw [Nat.succ_mul (n+1)]
    have he : 4*(off+(n+1)+7)*(2*w+1) =
        4*(off*(2*w+1))+4*(n*(2*w+1))+32*(2*w+1) := by ring
    simp only [Nat.add_assoc] at h ⊢
    nlinarith [h,Nat.zero_le (n*w)]

def packBound (L w n : ℕ) :=
  let siglen := 4*n+4
  let fw := 2*w+1
  let zn := (n+1)*(n+2*fw+10)
  let sn := (n+1)*(4*(n+7)*fw+n+25)
  2*(siglen+1)+1+(2*(zn+sn)+1+(2*(n+1)+1+(2*(zn+(6*L+5))+1+1)))

theorem writer_bound (L w n : ℕ) (f0 : W) (hw : f0.length=w) :
    (writer L w n f0).bound ≤ packBound L w n := by
  have hz := zeros_bound (MultiTapeTM.frame f0++MultiTapeTM.frame f0) 0 n
  have hc := zeros_bound (MultiTapeTM.frame (fill w)) 0 n
  have hs := picks_bound w 0 n
  simp only [List.length_append,length_frame,hw,fill,List.length_replicate,Nat.zero_add] at hz hc
  simp only [Nat.zero_add,Nat.add_zero] at hs
  have hp := (LamportUniformR.lengths (params w n) 0).2
  simp only [params,Nat.mul_zero,Nat.zero_add] at hp
  simp only [writer,tuple,cat,lit,framed,field,slice,List.length_nil,List.length_replicate,packBound]
  rw [show (Lamport.sigPw (params w n)).length=4*n+4 from hp]
  have hh : (n+1)*(n+(2*w+1)+10) ≤ (n+1)*(n+2*(2*w+1)+10) := by gcongr <;> omega
  simp only [← two_mul] at hz
  change (zeros (MultiTapeTM.frame (fill w)) 0 n).bound ≤ _ at hc
  omega

end VerifyPack

namespace Verify
def underlying (lp : Lamport.Params) (k : ℕ) :=
  LamportUniform.genCost lp k+LamportUniform.signCost lp+LamportUniform.verCost lp k

theorem underlying_cost (lp : Lamport.Params) (k : ℕ) (g : Impl IterOneWay.sig) :
    (LamportVerU.machine lp k (g.machine IterOneWay.Alg.eval)).cost ≤ underlying lp k*(g.machine IterOneWay.Alg.eval).cost^6 := by
  refine le_trans ?_ (LamportUniform.cost_le lp k g)
  let J := LamportUniform.impl lp k g
  have hv : J.machine Signature.Alg.verify=LamportVerU.machine lp k (g.machine IterOneWay.Alg.eval) := rfl
  rw [← hv]
  change _≤Signature.cost J
  unfold Signature.cost Machine.cost;omega

def factor (a : Resources) :=
  let w := a.p.outLen
  let n := a.n
  let B := limit a.param a.v w n
  let L := span a.param a.v w n
  let T := width w n
  let fallbackLen := 2*a.param.length+2*T+2*a.v+2*(T+1)+4
  let guardC := KM*(B+(1+(fallbackLen+1)+1)+1)^2
  let orderC := KM*(L+4*(8*(L+1)+2)+2*(6*(6*L+5)+4)+2)^2
  let packC := KM*(L+3*(8*(L+1)+2)+2*(VerifyPack.packBound L w n)+2)^2
  500000*((KM+6*3^42*65*241)*(3*B+6)^2)*(500000*guardC*(500000*orderC*
    (500000*((4*L+15921400)*a.E.cost)*(500000*packC*
      (underlying (VerifyPack.params w n) a.level*a.G.cost^6)))))

theorem cost (a : Resources) (m0 f0 : W) (hm : m0.length≤a.v) (hf : f0.length=a.p.outLen)
    (g : Impl IterOneWay.sig) (hG : a.G=g.machine IterOneWay.Alg.eval) :
    (verifier a.param m0 f0 a.v a.p.outLen a.n a.level a.E a.G).cost≤factor a := by
  let w := a.p.outLen
  let n := a.n
  let B := limit a.param a.v w n
  let L := span a.param a.v w n
  let d := fallback a.param m0 w n
  let T := width w n
  have hd : d.length≤2*a.param.length+2*T+2*a.v+2*(T+1)+4 := by
    have hh : ∀ y∈dummy w n,y.length=w := by simp [dummy,VerifyPack.fill]
    change (encodeTuple [a.param,encodeTuple (dummy w n),m0,bad w n]).length≤_
    rw [PRFMAC.length_four,Glue.length_encodeTuple_eq _ _ hh]
    simp only [dummy,List.length_replicate,bad,width,T]
    omega
  have hg := cost_pM_le _ (flags d).1 B
  simp only [guardP,pcount,pcount_putW] at hg
  have ho := (order L).cost
  change (order L).M.cost ≤ KM*(L+4*(8*(L+1)+2)+2*(2*(0+6*L+5)+1+(2*(0+6*L+5)+1+(2*(0+6*L+5)+1+(0+1))))+2)^2 at ho
  have hp := (VerifyPack.machine L w n f0).cost
  change _ ≤ KM*(L+3*(8*(L+1)+2)+2*(VerifyPack.writer L w n f0).bound+2)^2 at hp
  have hm' := VerifyPack.writer_bound L w n f0 hf
  let lp := VerifyPack.params w n
  have hv : (LamportVerU.machine lp a.level a.G).cost≤underlying lp a.level*a.G.cost^6 := by
    rw [hG];apply underlying_cost
  let chain (A B : Machine) (c d : ℕ) (hc : A.cost≤c) (hd : B.cost≤d) :=
    (Machine.cost_andThenLin_le_mul A B).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hc) hd)
  have guardCost : (guardM B d).cost ≤ KM*(B+(1+(2*a.param.length+2*T+2*a.v+2*(T+1)+4+1)+1)+1)^2 := by
    apply hg.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  have orderCost : (order L).M.cost ≤ KM*(L+4*(8*(L+1)+2)+2*(6*(6*L+5)+4)+2)^2 := by
    apply ho.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  have packCost : (VerifyPack.machine L w n f0).M.cost ≤ KM*(L+3*(8*(L+1)+2)+2*(VerifyPack.packBound L w n)+2)^2 := by
    apply hp.trans
    gcongr
  exact chain _ _ _ _ (cost_truncMP B) (chain _ _ _ _ guardCost (chain _ _ _ _ orderCost
    (chain _ _ _ _ (Carry.cost_onFirst_le ..) (chain _ _ _ _ packCost hv))))

theorem poly : Resources.B factor := by
  have ha := Resources.b_arg
  have hv := Resources.b_message
  have hw := Resources.b_width
  have hn := Resources.b_slots
  have he := Resources.b_enc
  have hg := Resources.b_ow
  have hk := Resources.b_level
  obtain ⟨c,d,h⟩ := LamportUniform.uniform
  have hvc : Resources.B (fun a => underlying (VerifyPack.params a.p.outLen a.n) a.level) := by
    apply MerkleBounds.Poly.of_le _ (fun a : Resources => h (VerifyPack.params a.p.outLen a.n) a.level)
    simp only [VerifyPack.params,Nat.zero_add]
    repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply MerkleBounds.Poly.pow | with_reducible apply MerkleBounds.Poly.add | with_reducible apply MerkleBounds.Poly.mul)
  unfold factor VerifyPack.packBound span limit width
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply MerkleBounds.Poly.pow | with_reducible apply MerkleBounds.Poly.add | with_reducible apply MerkleBounds.Poly.mul)

end Verify
end Foundations.GeneralLamport.Native
