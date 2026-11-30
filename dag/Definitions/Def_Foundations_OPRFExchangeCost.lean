import Definitions.Def_Foundations_OPRFExchange

/-! Uniform cost of the entire exchange including parsing, state routing,
both private parties, all alternating rounds and the receiver's final step. -/
namespace Foundations.OPRFDialogue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Turing Cslib
open MerkleBounds OTSessionLoop

theorem boot_cost (B : ℕ) (k : Word) : (boot B k).cost ≤ KM*(30*(B+k.length+1))^2 := by
  apply (cost_pM_le _ (boot_flags ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [bootP,pcount,DHM.pcount_emitW,pcount_frmN,length_frame];omega

theorem expose_cost (B : ℕ) : (expose B).cost ≤ KM*(300*(B+1))^2 := by
  apply (cost_parseM_le [1,2] (show (.prim (.copy 41 1) : Prog 42).LoopFree from trivial) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [packetCap,pcount];omega

theorem composeP {ι : Type} {z : ι → ℕ} {M A : ι → Machine}
    (hm : Poly z fun i => (M i).cost) (ha : Poly z fun i => (A i).cost) :
    Poly z fun i => ((M i).andThenLin (A i)).cost :=
  (((const 500000).mul hm).mul ha).of_le fun i => Machine.cost_andThenLin_le_mul ..

theorem protocol_poly {ι : Type} {z B t : ι → ℕ} {P S : ι → Party} {k : ι → Word} {F : ι → Machine}
    (hb : Poly z B) (ht : Poly z t) (hp : Poly z fun i => (P i).machine.cost)
    (hs : Poly z fun i => (S i).machine.cost) (hk : Poly z fun i => (k i).length)
    (hf : Poly z fun i => (F i).cost) :
    Poly z fun i => (protocol (B i) (t i) (P i) (S i) (k i) (F i)).cost := by
  have hc : Poly z fun i => packetCap (B i) := ((const 10).mul hb).add (const 6)
  have hswap := ((const KM).mul (((const 160).mul (hb.add (const 1))).pow 2)).of_le fun i => swap_cost (B i)
  have halfP (a : ι → Party) (h : Poly z fun i => (a i).machine.cost) : Poly z fun i => (half (B i) (a i)).cost :=
    composeP (((((const 4).mul hc).add (const 15921400)).mul h).of_le (fun i => Carry.cost_onFirst_le ..)) hswap
  have hr : Poly z fun i => (roundM (B i) (P i) (S i)).cost := composeP (halfP P hp) (halfP S hs)
  have hbuf := hc.add (hr.of_le fun i => MLoop.time_le_cost (roundM (B i) (P i) (S i)))
  have hrep := repeat_poly hbuf ht hr
  have hboot := ((const KM).mul (((const 30).mul ((hb.add hk).add (const 1))).pow 2)).of_le fun i => boot_cost (B i) (k i)
  have hex := ((const KM).mul (((const 300).mul (hb.add (const 1))).pow 2)).of_le fun i => expose_cost (B i)
  exact composeP hboot (composeP hrep (composeP hex hf))

end Foundations.OPRFDialogue
