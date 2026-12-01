import Definitions.Def_Foundations_SAEPBoundedTerminal
import Definitions.Def_BoundaryEncodingAudit

/-! A fixed clock cannot implement the old terminal specification on
arbitrarily long predictor replies. Two RSA frames share a first
component longer than the clock but require distinct decoded outputs. -/
namespace Foundations.SAEPTerminalLocality
open SigabaNeo Cslib Turing RSA SAEPDriverTransfer SAEPInstancePredictor SAEPBlindedPredictions

theorem unbounded_impossible (E : Machine) : ¬Decodes ⟨3,5⟩ 1 E := by
  intro law
  let rp : RSA.Params := ⟨3,5⟩
  have key : (5,7)∈primePairs rp.primeBits rp.e := by decide
  let s := List.replicate E.time false
  have zero : SAEPPlusRSA.number s=0 := by
    unfold SAEPPlusRSA.number
    simp only [s,List.reverse_replicate]
    simpa using RSATDF.InvModP.val_append_rep [] E.time
  let c := ctx (W rp) rp.e.size 35 0 1 1 rp.e
  have eqrun (r : List Bool) : E.run (encodeTuple [s,r,c])=E.run (MultiTapeTM.frame s) := by
    change E.run (MultiTapeTM.frame s ++ encodeTuple [r,c])=_
    apply BoundaryEncodingAudit.blind
    simp [s,MultiTapeTM.length_frame];omega
  have z := law (5,7) key 0 (by decide) 1 1 [] s
  have o := law (5,7) key 0 (by decide) 1 1 [true] s
  change E.run (encodeTuple [s,[],c])=PMF.pure (decoded 6 35 4 1 1 0 (SAEPPlusRSA.number s)) at z
  change E.run (encodeTuple [s,[true],c])=PMF.pure (decoded 6 35 4 1 1 1 (SAEPPlusRSA.number s)) at o
  rw [zero,eqrun] at z o
  have different : decoded 6 35 4 1 1 0 0 ≠ decoded 6 35 4 1 1 1 0 := by
    simp only [decoded,div_one,Units.val_one,one_mul,ZMod.cast_id',Nat.cast_zero,Nat.cast_one,
      sub_zero,zero_mul,inv_one]
    rw [ZMod.inv_eq_of_mul_eq_one 35 (2^4) 11 (by decide)]
    decide
  have bad := congrArg (fun μ : PMF (List Bool) => μ (decoded 6 35 4 1 1 0 0)) (z.symm.trans o)
  simpa [PMF.pure_apply,different,Ne.symm different] using bad
end Foundations.SAEPTerminalLocality
