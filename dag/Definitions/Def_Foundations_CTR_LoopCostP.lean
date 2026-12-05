import Definitions.Def_Foundations_CTR_LoopImplP

/-! # Uniform polynomial cost of the complete CTR implementation -/
set_option maxHeartbeats 1000000
namespace Foundations.CTRPad
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog CTRI GGMHM GlueP ElGamalM MerkleBounds

structure Params where
  p : Cipher.Params
  q : PRF.Params
  count : ℕ

def publicSize (i : Params) := (Cipher.paramsWord i.p).length+(PRF.paramsWord i.q).length+
  i.q.keyLen+i.q.inLen+i.q.outLen+i.count

theorem qword : Poly publicSize (fun i => (PRF.paramsWord i.q).length) := linear fun i => by unfold publicSize;omega
theorem pword : Poly publicSize (fun i => (Cipher.paramsWord i.p).length) := linear fun i => by unfold publicSize;omega
theorem keyB : Poly publicSize (fun i => i.q.keyLen) := linear fun i => by unfold publicSize;omega
theorem inB : Poly publicSize (fun i => i.q.inLen) := linear fun i => by unfold publicSize;omega
theorem outB : Poly publicSize (fun i => i.q.outLen) := linear fun i => by unfold publicSize;omega
theorem countB : Poly publicSize Params.count := linear fun i => by unfold publicSize;omega
theorem rB : Poly publicSize (fun i => rounds i.q i.count) := countB.of_le fun i => by unfold rounds;split <;> omega
theorem msgB : Poly publicSize (fun i => msgMax i.p) := pword.of_le fun i => by
  apply Finset.sup_le;intro n h
  change n ≤ (EtMM.pwE i.p).length
  have := ElGamalM.le_length_encFinset h;rw [EtMM.len_pwE];omega
theorem auxB : Poly publicSize (fun i => auxBd i.p i.q) :=
  (((const 2).mul inB).add ((const 2).mul msgB)).add (const 2)
theorem widthB : Poly publicSize (fun i => width i.q) :=
  (((((const 2).mul qword).add ((const 2).mul keyB)).add ((const 2).mul inB)).add (const 3)).add outB
theorem budgetB : Poly publicSize (fun i => budget i.p i.q (rounds i.q i.count)) := by
  unfold budget inBd
  repeat' first | with_reducible apply const | with_reducible exact pword | with_reducible exact auxB | with_reducible exact keyB | with_reducible exact inB | with_reducible exact rB | with_reducible exact widthB | with_reducible apply Poly.add | with_reducible apply Poly.mul

def inputBound (q : PRF.Params) (B n : ℕ) :=
  KM*(B+3*(8*B+2)+3*q.inLen+(n+1)*((PRF.paramsWord q).length+100*(B+q.inLen+1))+100*(B+q.inLen+1)+10)^2

theorem input_cost (enc : Bool) (p : Cipher.Params) (q : PRF.Params) (n : ℕ) :
    (inM enc p q n).cost ≤ inputBound q (budget p q n) n := by
  let B := budget p q n
  have hs : (splitQ B n).pcount ≤ 8*B+2 := by unfold splitQ;split <;> simp [pcount,Prog.nop,pcount_rdN]
  have he : (emit q B).pcount ≤ (PRF.paramsWord q).length+100*(B+q.inLen+1) := by
    simp [emit,pcount,pcount_putW,pcount_frmL,pcount_frmN,ModeFactors.revPC];omega
  have hp (b : Bool) : (inP b q B n).pcount ≤ (n+1)*((PRF.paramsWord q).length+100*(B+q.inLen+1))+100*(B+q.inLen+1) := by
    have h := Nat.mul_le_mul_left n he
    cases b <;> simp [inP,init,queueP,pcount,pcount_rep,pcount_rdL,pcount_frmL,pcount_putW,
      ModeFactors.revPC,CTRR.oneW,Nat.add_mul] <;> omega
  cases enc
  · apply (cost_parseM_le [1,2,3] (in_shape false q B n).1 B B).trans
    apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
    change _ ≤ B+3*(8*B+2)+3*q.inLen+(n+1)*((PRF.paramsWord q).length+100*(B+q.inLen+1))+100*(B+q.inLen+1)+10
    have := hp false; simp only [List.length_cons,List.length_nil] ; omega
  · apply (cost_parseCM_le [1,2,3] q.inLen (in_shape true q B n).1 B B).trans
    apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
    change _ ≤ B+3*(8*B+2)+3*q.inLen+(n+1)*((PRF.paramsWord q).length+100*(B+q.inLen+1))+100*(B+q.inLen+1)+10
    have := hp true; simp only [List.length_cons,List.length_nil];omega

theorem inputs (b : Bool) : Poly publicSize (fun i => (inM b i.p i.q (rounds i.q i.count)).cost) := by
  have hb : Poly publicSize (fun i => inputBound i.q (budget i.p i.q (rounds i.q i.count)) (rounds i.q i.count)) := by
    unfold inputBound
    repeat' first | with_reducible apply const | with_reducible exact budgetB | with_reducible exact inB | with_reducible exact rB | with_reducible exact qword | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  exact hb.of_le (fun i => input_cost b i.p i.q (rounds i.q i.count))

theorem outputs (b : Bool) : Poly publicSize (fun i => (outM b (budget i.p i.q (rounds i.q i.count)) (rounds i.q i.count)).cost) := by
  apply Poly.of_le _ (fun i => out_cost b _ _)
  repeat' first | with_reducible apply const | with_reducible exact budgetB | with_reducible exact rB | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem impl_cost : ∃ K D : ℕ, ∀ i : Params, ∀ f : Impl PRF.sig,
    Cipher.cost (impl i.p i.q i.count f) ≤ K*(publicSize i+1)^D*(PRF.cost f)^6 := by
  obtain ⟨C,E,h⟩ := cost
  let j := fun i : Params => (⟨i.q,auxBd i.p i.q,rounds i.q i.count⟩ : Index)
  have hp : Poly publicSize (fun i => size (j i)) := ((((qword.add keyB).add inB).add outB).add auxB).add rB
  have hx := (const C).mul ((hp.add (const 1)).pow E)
  let H := fun b (i : Params) => 500000*(inM b i.p i.q (rounds i.q i.count)).cost*
    (500000*(C*(size (j i)+1)^E)*(outM b (budget i.p i.q (rounds i.q i.count)) (rounds i.q i.count)).cost)
  have hf (b : Bool) : Poly publicSize (H b) := ((const 500000).mul (inputs b)).mul (((const 500000).mul hx).mul (outputs b))
  obtain ⟨K,D,hK⟩ := (hf true).add (hf false)
  refine ⟨K,D,fun i f => ?_⟩
  have hm (b : Bool) : (mode b i.p i.q i.count f).cost ≤ H b i*(PRF.cost f)^6 := by
    let r := rounds i.q i.count
    let e := eval i.q (auxBd i.p i.q) r f
    let o := outM b (budget i.p i.q r) r
    let a := inM b i.p i.q r
    have he : e.cost ≤ C*(size (j i)+1)^E*(PRF.cost f)^6 := h (j i) f
    calc (mode b i.p i.q i.count f).cost ≤ 500000*a.cost*(e.andThenLin o).cost := Machine.cost_andThenLin_le_mul .. 
      _ ≤ 500000*a.cost*(500000*e.cost*o.cost) := Nat.mul_le_mul_left _ (Machine.cost_andThenLin_le_mul ..)
      _ ≤ 500000*a.cost*(500000*(C*(size (j i)+1)^E*(PRF.cost f)^6)*o.cost) := by gcongr
      _ = _ := by change _ = 500000*a.cost*(500000*(C*(size (j i)+1)^E)*o.cost)*(PRF.cost f)^6;ring
  have hc : Cipher.cost (impl i.p i.q i.count f) = (mode true i.p i.q i.count f).cost+(mode false i.p i.q i.count f).cost := by
    have h1 : (impl i.p i.q i.count f).machine Cipher.Alg.enc = mode true i.p i.q i.count f := rfl
    have h2 : (impl i.p i.q i.count f).machine Cipher.Alg.dec = mode false i.p i.q i.count f := rfl
    simp only [Cipher.cost,Machine.cost,h1,h2];ring
  rw [hc]
  exact (Nat.add_le_add (hm true) (hm false)).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (hK i))

end Foundations.CTRPad
