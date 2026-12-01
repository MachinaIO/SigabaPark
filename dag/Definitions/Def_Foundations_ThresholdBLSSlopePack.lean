import Definitions.Def_Foundations_ThresholdBLSProductMatrix
import Definitions.Def_Foundations_ThresholdBLSRuntimeCommit

/-! Convert the cap-sized product queue into the packed scalar vector consumed by the public commitment and signing machines. -/
namespace Foundations.ThresholdBLSSlopePack
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSRowTape
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
def w := ThresholdBLSSetupMatrix.wordWidth P
def args := ThresholdBLSMaskWords.concat (List.ofFn fun i : Fin N => Expr.take (k P) (.reg i.val))
noncomputable def stage (N : ℕ) := route (List.replicate N (w P)) (args P (N:=N))
noncomputable def machine := (ThresholdBLSProductMatrix.shamir P p (w P)).andThenLin (stage P N).M

theorem pack (a : Fin N → F P) :
    (stage P N).M.run (encodeTuple (List.ofFn fun i => toBits (w P) (a i).val))=
    PMF.pure (PrimeShamirTapeSchemes.pack (k P) a) := by
  let ws := List.ofFn fun i => toBits (w P) (a i).val
  have len : ws.map List.length=List.replicate N (w P) := by simp [ws,List.map_ofFn,Function.comp_def]
  rw [stage,route_run _ _ ws len,args,ThresholdBLSMaskWords.eval_concat,List.map_ofFn]
  have lo : k P≤w P := by unfold k w ThresholdBLSSetupMatrix.wordWidth;omega
  apply congrArg PMF.pure
  simp [eval,ws,Function.comp_def,ModArith.take_toBits _ _ _ lo,PrimeShamirTapeSchemes.pack]

theorem run (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) :
    (machine P p).run (List.ofFn fun i => decide (i∈J))=
    PMF.pure (PrimeShamirTapeSchemes.pack (k P) (ThresholdBLSEmbedding.slope P (ThresholdBLSShamir.matrix P p)
      (ThresholdBLSShamirProduct.direction P p J denied))) := by
  have hp : 2*P.val.q≤2^w P := by
    unfold w ThresholdBLSSetupMatrix.wordWidth
    rw [show P.val.q.log2+2=(P.val.q.log2+1)+1 by omega,pow_succ]
    have h := Nat.lt_log2_self (n:=P.val.q);omega
  rw [machine,Machine.run_andThenLin,ThresholdBLSProductMatrix.slopes _ _ _ hp _ denied,PMF.pure_bind]
  exact pack ..

end Foundations.ThresholdBLSSlopePack
