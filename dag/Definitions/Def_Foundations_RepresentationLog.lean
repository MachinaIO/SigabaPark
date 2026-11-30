import Definitions.Def_Foundations_CurveField
import Definitions.Def_Foundations_CurveModel

/-! # Computing a discrete logarithm from two representations
Boneh–Shoup Fact 10.3, p. 415. The extractor receives the four scalar words.
It performs two modular subtractions, one Fermat inversion, and a multiplication.
The computation is independent of the representation of the ambient group.
-/
namespace Foundations.RepresentationLog
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires CurveField
def instructions : List Instr :=
  [⟨.minus,.r 0,.r 2⟩,⟨.minus,.r 4,.r 2⟩,⟨.fermat,.r 0,.c 0⟩,⟨.times,.r 2,.r 0⟩]
noncomputable def extractor (q : ℕ) := ShamirRoot.seq (compile q instructions 4) (route (sizes q 8) (.reg 0))
noncomputable def bound (q : ℕ) := 500000*(compile q instructions 4).bound*(route (sizes q 8) (.reg 0)).bound
def answer (q a b c d : ℕ) :=
  DLog.ECParams.subm q a c * DLog.ECParams.invm q (DLog.ECParams.subm q d b) % q

theorem machine_run (q a b c d : ℕ) (hq : 1<q) (ha : a<q) (hb : b<q) (hc : c<q) (hd : d<q) :
    (extractor q).M.run (encodeTuple (fields q [a,b,c,d]))=PMF.pure (word q (answer q a b c d)) := by
  let xs := [a,b,c,d]
  have valid : Valid instructions 4 := by simp [Valid,instructions,Instr.OK,Arg.OK]
  have hs : ∀ x∈xs,x<q := by simpa [xs] using And.intro ha ⟨hb,hc,hd⟩
  have op := law q hq instructions xs valid hs
  have l : (fields q (execute q instructions xs)).map List.length=sizes q 8 := by rw [lens];rfl
  exact (followed _ _ _ _ op).trans (route_run _ _ _ l)

theorem recover {G : Type*} [Group G] (q : ℕ) (hq : q.Prime) (g : G) (hg : orderOf g=q)
    (γ a b c d : ℕ) (hγ : γ<q) (ha : a<q) (hb : b<q) (hc : c<q) (hd : d<q)
    (hneq : (a,b)≠(c,d)) (heq : g^a*(g^γ)^b=g^c*(g^γ)^d) :
    (extractor q).M.cost≤bound q ∧
    (extractor q).M.run (encodeTuple (fields q [a,b,c,d]))=PMF.pure (word q γ) := by
  haveI : Fact q.Prime := ⟨hq⟩
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add,pow_eq_pow_iff_modEq,hg] at heq
  have eq := (ZMod.natCast_eq_natCast_iff _ _ q).mpr heq
  push_cast at eq
  have den : (d:ZMod q)-b≠0 := by
    intro e
    have db := sub_eq_zero.mp e
    have ac : (a:ZMod q)=c := by simpa only [db,add_left_inj] using eq
    have e1 := congrArg ZMod.val ac
    have e2 := congrArg ZMod.val db
    simp only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb,ZMod.val_natCast_of_lt hc,ZMod.val_natCast_of_lt hd] at e1 e2
    exact hneq (Prod.ext e1 e2.symm)
  let u := DLog.ECParams.subm q d b
  have castu : (u:ZMod q)=(d:ZMod q)-b := CurveModel.cast_sub _ _ _ hq.pos
  have inv : ((DLog.ECParams.invm q u:ℕ):ZMod q)=(u:ZMod q)⁻¹ := by
    rw [DLog.ECParams.invm,DLog.powMod_eq,ZMod.natCast_mod,Nat.cast_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,show q-2+1=q-1 by have := hq.two_le;omega]
    exact ZMod.pow_card_sub_one_eq_one (castu ▸ den)
  have fieldEq : ((answer q a b c d : ℕ) : ZMod q)=γ := by
    change (((DLog.ECParams.subm q a c * DLog.ECParams.invm q u)%q:ℕ):ZMod q)=_
    rw [ZMod.natCast_mod,Nat.cast_mul,CurveModel.cast_sub _ _ _ hq.pos,inv,castu]
    apply (mul_right_cancel₀ den)
    rw [mul_assoc,inv_mul_cancel₀ den,mul_one]
    linear_combination eq
  have value := congrArg ZMod.val fieldEq
  have hv : answer q a b c d < q := Nat.mod_lt _ hq.pos
  have v₁ : ((answer q a b c d : ℕ):ZMod q).val = answer q a b c d := ZMod.val_natCast_of_lt hv
  have v₂ : ((γ : ℕ):ZMod q).val=γ := ZMod.val_natCast_of_lt hγ
  have en : answer q a b c d=γ := v₁.symm.trans (value.trans v₂)
  exact ⟨(extractor q).cost,(machine_run q a b c d hq.one_lt ha hb hc hd).trans
    (congrArg (fun t => PMF.pure (word q t)) en)⟩
end Foundations.RepresentationLog
