import Definitions.Def_Foundations_ThresholdBLSReplyPacket
import Definitions.Def_Foundations_ThresholdBLSWireRows

/-! The local signing processor turns a paired ordinary response and private runtime
row coefficients into the exact threshold reply, including quota rejection. -/
namespace Foundations.ThresholdBLSReply
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSLinear ThresholdBLSRowTape
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N : ℕ}

def sizes (N : ℕ) := [1,k P*N,g1Width P,k P*N,g1Width P]
noncomputable def yes (N : ℕ) :=
  let rows := ThresholdBLSRowBatch.batch P N (g1Width P) (g1 P).M
  ShamirRoot.seq (route (sizes P N) (.drop 3 .input)) ⟨rows,rows.cost,le_rfl⟩
noncomputable def stage (N : ℕ) := branch (bytes (sizes P N)) (yes P N) (route (sizes P N) (.literal []))
noncomputable def machine (N B : ℕ) := (ThresholdBLSReplyPacket.machine B (k P*N) (g1Width P)).andThenLin (stage P N).M

theorem rejected (B : ℕ) (h c b v : W)
    (hr : (encodeTuple [[],h]).length≤B) (hp : (encodeTuple [c,b,v]).length≤B) :
    (machine P N B).run (encodeTuple [encodeTuple [[],h],encodeTuple [c,b,v]])=PMF.pure [] := by
  let z := List.replicate (k P*N) false
  let y := List.replicate (g1Width P) false
  let ws := [[false],z,y,z,y]
  have l : ws.map List.length=sizes P N := by simp [ws,z,y,sizes]
  rw [machine,Machine.run_andThenLin,ThresholdBLSReplyPacket.run _ _ _ _ _ _ _ _ hr hp,if_pos rfl,PMF.pure_bind]
  change (stage P N).M.run (encodeTuple ws)=_
  rw [stage,branch_run _ _ _ _ (by rw [enc_len,l])]
  change (route (sizes P N) (.literal [])).M.run (encodeTuple ws)=_
  exact route_run _ _ ws l

theorem accepted {R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
    (mat : Fin N → ThresholdSpanSharing.Form (F P) R) (u r : R) (a h : F P) (v : W) (B : ℕ)
    (hr : (encodeTuple [sign P a h,encode P h]).length≤B)
    (hp : (encodeTuple [pack (k P) (ThresholdBLSEmbedding.slope P mat u),
      pack (k P) (ThresholdBLSEmbedding.offset P mat r),v]).length≤B) :
    (machine P N B).run (encodeTuple [encodeTuple [sign P a h,encode P h],
      encodeTuple [pack (k P) (ThresholdBLSEmbedding.slope P mat u),pack (k P) (ThresholdBLSEmbedding.offset P mat r),v]])=
        PMF.pure (encodeTuple (List.ofFn fun i => sign P (mat i (a,r+a • u)) h)) := by
  let c := pack (k P) (ThresholdBLSEmbedding.slope P mat u)
  let b := pack (k P) (ThresholdBLSEmbedding.offset P mat r)
  let ws := [[true],c,sign P a h,b,encode P h]
  have l : ws.map List.length=sizes P N := by simp [ws,c,b,sizes,sign,g1_len]
  have ne : sign P a h≠[] := by
    intro e
    have eq := congrArg List.length e
    simp [sign,g1_len,g1Width,CurvePoint.size] at eq
  rw [machine,Machine.run_andThenLin,ThresholdBLSReplyPacket.run _ _ _ _ _ _ _ _ hr hp,if_neg ne,PMF.pure_bind]
  change (stage P N).M.run (encodeTuple ws)=_
  rw [stage,branch_run _ _ _ _ (by rw [enc_len,l])]
  change (yes P N).M.run (encodeTuple ws)=_
  rw [yes,followed _ _ _ _ (route_run _ _ ws l)]
  exact ThresholdBLSVectors.signing_vector P mat u r a h

end Foundations.ThresholdBLSReply
