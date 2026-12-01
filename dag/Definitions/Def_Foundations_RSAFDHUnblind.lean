import Definitions.Def_Foundations_AccumulatorSignedPower
import Definitions.Def_Foundations_RSARevealDivisor

/-! # Compiled RSA-FDH unblinding for the marked coordinate
The runtime registers contain the blinder, modulus and returned signature.
For a unit blinder the same program extracts a challenge root for any public
exponent and any challenge value, including nonunit challenges. -/
namespace Foundations.RSAFDHUnblind
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashWires RSAHashStages

def feed := tuple [.cat (.reg 0) (.reg 1),.literal [true],.reg 0,.reg 1,.reg 2,.literal (toBits 1 1)]
noncomputable def machine (L : ℕ) := (route [L,L,L] feed).M.andThenLin (AccumulatorSignedPower.machine L 1)

set_option maxHeartbeats 800000 in
theorem extract (L n e : ℕ) [NeZero n] (hn : n<2^L) (hn1 : 1<n) (a : (ZMod n)ˣ) (z y : ZMod n)
    (masked : z^e=(a : ZMod n)^e*y) :
    ∃ x : ZMod n,x^e=y ∧ (machine L).run
      (encodeTuple [toBits L (a : ZMod n).val,toBits L n,toBits L z.val])=PMF.pure (encodeTuple [toBits L x.val]) := by
  let av := (a : ZMod n).val
  have ha : av<n := ZMod.val_lt _
  have cop := ZMod.val_coe_unit_coprime a
  obtain ⟨t,ht,hw⟩ : ∃ t : ℕ,t*av%n=1 ∧ val (BezoutInverseMachine.coefficient L av n)=t :=
    ⟨_,((RSATDF.InvModP.run_invProg L av n (ha.trans hn) hn hn1).2 cop).2,rfl⟩
  have hm : (t : ZMod n)*(a : ZMod n)=1 := by
    have hcon : t*av ≡ 1 [MOD n] := ht.trans (Nat.mod_eq_of_lt hn1).symm
    have hc := (ZMod.natCast_eq_natCast_iff ..).mpr hcon
    simpa [av] using hc
  refine ⟨z*t,?_,?_⟩
  · rw [mul_pow,masked]
    calc
      _ = ((t : ZMod n)*(a : ZMod n))^e*y := by rw [mul_pow];ring
      _ = y := by simp [hm]
  let ws := [toBits L av,toBits L n,toBits L z.val]
  have feedLaw := route_run [L,L,L] feed ws (by simp [ws])
  have pack : eval id (encodeTuple ws) ws feed=AccumulatorSignedPower.input L 1 n z.val av 1 true := by
    simp [feed,ws,eval,AccumulatorSignedPower.input,AccumulatorSignedPower.rest]
    rfl
  rw [pack] at feedLaw
  change (machine L).run (encodeTuple ws)=_
  rw [machine,Machine.run_andThenLin,feedLaw,PMF.pure_bind,
    AccumulatorSignedPower.run_machine L 1 n z.val av 1 true hn hn1 (ZMod.val_lt _) ha cop (by decide)]
  simp [ZMod.val_mul,ZMod.val_natCast,hw,Nat.mul_mod_mod]
end Foundations.RSAFDHUnblind
