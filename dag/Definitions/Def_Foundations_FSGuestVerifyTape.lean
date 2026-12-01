import Definitions.Def_Foundations_FSGuestCandidate
import Definitions.Def_Foundations_FSSignatureReplay

/-! # Native deterministic verdict for the ROM signature guest
The final signature guest executes the Sigma implementation's actual verifier
and tests the entire returned word for the canonical one-field encoding of true.
Malformed implementation output has the same verdict as the trusted out1 parser.
The machine's clock and description cost are bounded uniformly in the verifier cost. -/
namespace Foundations.FSGuestVerifyTape
open Classical Cslib SigabaNeo ROM SigmaProtocol SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM
def yes := encodeTuple [encBit true]
def code : Prog 42 := putW 1 yes ⨾ .prim (.eq 0 1 41)
noncomputable def test (n : ℕ) := boundedM code n
theorem test_law (n : ℕ) (raw : Word) (fit : raw.length≤n) :
    (test n).run raw=PMF.pure [decide (raw=yes)] := by
  rw [test,run_boundedM code (by simp [code,LoopFree,loopFree_putW])
    (by unfold code yes encBit CoinFree;decide),List.take_of_length_le (by omega : raw.length≤n+1)]
  simp [code,run_seq,run_prim,run_putW,Prim.apply,inputStore]
theorem parsed (raw : Word) : (decodeTuple 1 raw).getD 0 []=encBit true ↔ raw=yes := by
  constructor
  · intro ok
    classical
    by_cases g : ∃ xs : List Word,xs.length=1 ∧ encodeTuple xs=raw
    · obtain ⟨xs,hl,rfl⟩ := g
      obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
      rw [show 1=[w].length from rfl,decodeTuple_encodeTuple,List.getD_cons_zero] at ok
      rw [ok];rfl
    · simp [decodeTuple,g,encBit,List.replicate_succ] at ok
  · rintro rfl
    simp [yes,show decodeTuple 1 (encodeTuple [encBit true])=[encBit true] from decodeTuple_encodeTuple [encBit true]]
noncomputable def machine (M : Machine) := M.andThenLin (test M.time)
theorem law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y)
    (t c z : Word) :
    (machine (I.machine Alg.verify)).run (encodeTuple [paramsWord R p,R.encY y,t,c,z]) =
      PMF.pure (if Accepting p I y t c z then encBit true else encBit false) := by
  classical
  let M := I.machine Alg.verify
  let x := encodeTuple [paramsWord R p,R.encY y,t,c,z]
  obtain ⟨raw,hr⟩ := run_pure_of_det M (I.deterministic Alg.verify (by decide)) x
  have cap : raw.length≤M.time := length_le_time_of_mem _ _ _ (by rw [hr];simp)
  have result : verify p I y t c z=PMF.pure ((decodeTuple 1 raw).getD 0 []) := by
    unfold verify out1 SigabaNeo.Impl.run
    change ((M.run x).map _).map _=_
    rw [hr,PMF.pure_map,PMF.pure_map];rfl
  change (machine M).run x=_
  rw [machine,Machine.run_andThenLin,hr,PMF.pure_bind,test_law _ _ cap]
  by_cases g : raw=yes
  · have ok : Accepting p I y t c z := by rw [Accepting,result,(parsed raw).mpr g];simp
    simp [ok,g,encBit]
  · have bad := mt (parsed raw).mp g
    have no : ¬Accepting p I y t c z := by rw [Accepting,result,PMF.pure_apply,if_neg (Ne.symm bad)];exact zero_ne_one
    simp [no,g,encBit]
theorem uniform : ∃ C d : ℕ,∀ M : Machine,(machine M).cost≤C*(M.cost+1)^d := by
  have bound (n : ℕ) : (test n).cost≤(KM+6*3^42*65*241)*(20*(n+1))^2 := by
    apply (cost_boundedM_le _ (by simp [code,LoopFree,loopFree_putW]) _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [code,pcount,pcount_putW,yes,encBit,encodeTuple_cons,encodeTuple_nil];omega
  refine ⟨500000*(KM+6*3^42*65*241)*400,3,fun M => ?_⟩
  apply (Machine.cost_andThenLin_le_mul ..).trans
  have le := Nat.mul_le_mul_left (500000*M.cost) (bound M.time)
  apply le.trans
  have power := Nat.pow_le_pow_left (Nat.add_le_add_right M.time_le_cost 1) 2
  calc _ = (500000*(KM+6*3^42*65*241)*400)*M.cost*(M.time+1)^2 := by ring
       _ ≤ (500000*(KM+6*3^42*65*241)*400)*(M.cost+1)*(M.cost+1)^2 := by gcongr <;> omega
       _ = _ := by ring
end Foundations.FSGuestVerifyTape
