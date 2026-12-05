import Definitions.Def_Foundations_MultiKeyQueryTape

/-! A complete local fresh-key left-or-right reply on the original query wire. -/
namespace Foundations.MultiKeyLocalTape
open SigabaNeo Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP GGMHM

def mask : Prog 42 := .ifBlank 10 (.prim (.clear 41)) (.prim (.copy 41 9))

def cap (p : Cipher.Params) (t : ℕ) := 16*(t+EtMR.maxL p.msgLens+1)

noncomputable def post (n : ℕ) := parseM [9,10] mask n n

theorem post_run (n : ℕ) (w : List Bool) (b : Bool) (h : 2*w.length+5 ≤ n) :
    (post n).run (encodeTuple [w,EtMM.flagW b]) = PMF.pure (if b then w else []) := by
  cases b <;> rw [post,run_parseM _ (by unfold Reserved;decide) _ (by trivial) (by rfl) _ _ _ rfl
    (by simp [EtMM.flagW];omega) (by simp [EtMM.flagW,PRFMAC.length_two];omega)] <;>
    simp [mask,run_ifBlank,run_prim,Prim.apply,ld,updApp,Function.update_apply,EtMM.flagW]

noncomputable def machine (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (T : ℕ) :=
  let M := MultiKeyDrawTape.machine p I
  let n := cap p M.time
  Carry.carry (MultiKeyQueryTape.machine p b T) M (post n) n

theorem law (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (T : ℕ) (q : List Bool) (hq : q.length ≤ T) :
    (machine p I b T).run q = (match CPACipher.lorPair p b q with
      | none => PMF.pure [] | some m => Cipher.cipherLaw p I m) := by
  let M := MultiKeyDrawTape.machine p I
  let n := cap p M.time
  let o := CPACipher.lorPair p b q
  have hm : (o.getD []).length ≤ EtMR.maxL p.msgLens := by
    cases he : CPACipher.lorPair p b q with
    | none => simp [o,he]
    | some m =>
      obtain ⟨x,y,_,hx,hy,hmsg⟩ := CTRR.lorPair_some p he
      simp only [o,he,Option.getD_some,hmsg]
      split
      · exact EtMR.le_maxL _ hy
      · exact EtMR.le_maxL _ hx
  have hv : (EtMM.flagW o.isSome).length ≤ 1 := by cases o <;> simp [EtMM.flagW]
  have bound : (MultiKeyQueryTape.packet o).length ≤ n := by
    simp only [MultiKeyQueryTape.packet,PRFMAC.length_two,GGM.length_encodeTuple',List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at *
    unfold n cap
    omega
  rw [machine,Carry.run_carry_tuple _ _ _ n q (encodeTuple [o.getD []]) [EtMM.flagW o.isSome]
    (MultiKeyQueryTape.law p b T q hq) bound]
  change ((M.run (encodeTuple [o.getD []])).bind _) = _
  have replace : ((M.run (encodeTuple [o.getD []])).bind fun w => (post n).run (encodeTuple [w,EtMM.flagW o.isSome])) =
      (M.run (encodeTuple [o.getD []])).bind (fun w => PMF.pure (if o.isSome then w else [])) := by
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    apply post_run
    have := ElGamalM.length_le_time_of_mem M _ w hw
    unfold n cap
    omega
  rw [replace]
  change _ = (match o with | none => PMF.pure [] | some m => Cipher.cipherLaw p I m)
  cases he : o with
  | none => simp
  | some m =>
    obtain ⟨x,y,_,hx,hy,hmsg⟩ := CTRR.lorPair_some p he
    simpa [M] using MultiKeyDrawTape.law p I m (by rw [hmsg];split <;> assumption)

def budget (p : Cipher.Params) (T e : ℕ) :=
  let d := MultiKeyDrawTape.budget p e
  let n := cap p d
  250000000000 * MultiKeyQueryTape.bound p T * (KM*(17*n+20)^2) * Carry.onFirstFactor n * d

theorem cost (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (T : ℕ) :
    (machine p I b T).cost ≤ budget p T (I.machine Cipher.Alg.enc).cost := by
  let M := MultiKeyDrawTape.machine p I
  let n := cap p M.time
  let d := MultiKeyDrawTape.budget p (I.machine Cipher.Alg.enc).cost
  have hd : M.cost ≤ d := MultiKeyDrawTape.cost .. 
  have ht : M.time ≤ d := (Nat.le_add_right _ M.descLen).trans hd
  have hn : n ≤ cap p d := by unfold n cap;omega
  have hp : (post n).cost ≤ KM*(17*(cap p d)+20)^2 := by
    apply (cost_parseM_le [9,10] (Q := mask) (by trivial) n n).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [mask,pcount]
    omega
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor budget
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (MultiKeyQueryTape.cost ..)) hp)
    (by change 4*n+15921400 ≤ 4*(cap p d)+15921400;omega)) hd

end Foundations.MultiKeyLocalTape
