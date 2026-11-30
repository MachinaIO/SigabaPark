import Definitions.Def_Foundations_SigmaParallel
import Definitions.Def_Foundations_LogFieldCorrect
import Definitions.Def_Foundations_GQTape
import Definitions.Def_Foundations_SigmaSelection

/-! # Okamoto collision postprocessing on tapes
Boneh–Shoup, Theorem 19.23. The prover knows the first representation;
extraction supplies the second. The two subtractions and division operate on
runtime scalar words, including when the numerator is zero. -/
namespace Foundations.OkamotoCollisionTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open Cslib Turing ShamirRoot RSAHashStages RSAHashWires GQTape
open SchnorrM SchnorrM.SchnorrImpl LogFieldShift
abbrev sc (P : ZP) (b : ZMod P.q) := Schnorr.sc P b.val
def productArg (P : ZP) := tuple [.literal (toBits (Sw P) P.q),.reg 1,.reg 0,.literal (toBits (Sw P) (P.q-2))]
noncomputable def solve (P : ZP) (v : P.Valid) :=
  let w := Sw P
  seq (save [w,w,w,w] (pairArg 0 2) (LogFieldCorrect.correct P v w))
    (seq (save [w,w,w,w,w] (pairArg 4 2) (LogFieldCorrect.correct P v w))
    (seq (route [w,w,w,w,w,w] (productArg P)) (SigmaParallel.stage (AccumulatorPower.machine w w))))

theorem sub (P : ZP) [NeZero P.q] (v : P.Valid) (a b : ZMod P.q) :
    (LogFieldCorrect.correct P v (Sw P)).M.run (encodeTuple [sc P a,sc P b])=PMF.pure (sc P (a-b)) := by
  simpa only [sc,val_sc v b.val_lt,ZMod.natCast_zmod_val] using
    LogFieldCorrect.correct_run P v (Sw P) a (sc P b) (length_sc _)

theorem solve_run (P : ZP) [Fact P.q.Prime] (v : P.Valid) (a b c d : ZMod P.q) (ne : b≠d) :
    (solve P v).M.run (encodeTuple [sc P a,sc P b,sc P c,sc P d])=
      PMF.pure (encodeTuple [sc P ((a-c)/(d-b))]) := by
  let w := Sw P
  have A := save_run [w,w,w,w] (pairArg 0 2) (LogFieldCorrect.correct P v w) [sc P a,sc P b,sc P c,sc P d]
    (sc P (a-c)) (by simp [sc,w,length_sc]) (by simpa [pairArg,eval] using sub P v a c)
  have B := save_run [w,w,w,w,w] (pairArg 4 2) (LogFieldCorrect.correct P v w) [sc P (a-c),sc P a,sc P b,sc P c,sc P d]
    (sc P (d-b)) (by simp [sc,w,length_sc]) (by simpa [pairArg,eval] using sub P v d b)
  let fields := [sc P (d-b),sc P (a-c),sc P a,sc P b,sc P c,sc P d]
  have RT := route_run [w,w,w,w,w,w] (productArg P) fields (by simp [fields,sc,w,length_sc])
  rw [solve,followed _ _ _ _ A,followed _ _ _ _ B,followed _ _ _ _ RT]
  have hq : P.q < 2^w := Nat.lt_log2_self
  have L := AccumulatorPower.run_machine w w P.q (a-c).val (d-b).val (P.q-2) hq (a-c).val_lt (d-b).val_lt (by omega)
  have E : eval id (encodeTuple fields) fields (productArg P)=AccumulatorPower.input w w P.q (a-c).val (d-b).val (P.q-2) := by
    simp [productArg,fields,eval,AccumulatorPower.input,sc,sc_eq,w]
  rw [E]
  change (AccumulatorPower.machine w w).run _=_
  rw [L,sc,sc_eq]
  have eq : ((a-c)/(d-b)).val=((a-c).val*(d-b).val^(P.q-2))%P.q := by
    rw [div_eq_mul_inv,←fermat_inv (sub_ne_zero.mpr ne.symm),←ZMod.val_natCast]
    simp
  rw [eq]

theorem recover (P : ZP) [Fact P.q.Prime] (v : P.Valid) (a b c d h y : ZMod P.q)
    (first : a+b*h=y) (second : c+d*h=y) (diff : b≠d) :
    (solve P v).M.run (encodeTuple [sc P a,sc P b,sc P c,sc P d])=PMF.pure (encodeTuple [sc P h]) := by
  rw [solve_run P v a b c d diff,SigmaSelection.okamoto_collision first second diff]
end Foundations.OkamotoCollisionTape
