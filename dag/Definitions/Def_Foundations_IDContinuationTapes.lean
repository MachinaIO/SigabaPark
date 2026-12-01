import Definitions.Def_Foundations_IDDispatchCall
/-! # Moving a saved request and its bounded external reply into the postprocessor
The forwarding phase leaves both the saved source packet and the decision
record on the common tape layout. The continuation consumes its scratch
registers and supplies a fresh two-field input to the postprocessing machine. -/
namespace Foundations.IDContinuationTapes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open EtMR ElGamalM GGMRoutine GlueP GGMHM
abbrev W := List Bool
def snapshot (q st d stage reply : W) : Store 42 :=
  Function.update (Function.update (Function.update (vA q st) 41 d) 36 stage) 37 reply
def clearPorts : Prog 42 :=
  .prim (.copy 39 40) ⨾ .prim (.clear 40) ⨾ .prim (.copy 2 37) ⨾
    .prim (.clear 37) ⨾ .prim (.clear 36) ⨾ .prim (.clear 41)
def collect (B : ℕ) := clearPorts ⨾ stA B
theorem normalize (q st d stage reply : W) :
    clearPorts.run (snapshot q st d stage reply)=Function.update (lv [] reply) 39 (encodeTuple [q,st]) := by
  funext i
  fin_cases i <;> rfl
theorem collect_run (B : ℕ) (q st d stage reply : W) (hs : (encodeTuple [q,st]).length≤B) (hr : reply.length≤B) :
    (collect B).run (snapshot q st d stage reply)=vA (encodeTuple [q,st]) reply := by
  rw [collect,run_seq,normalize,run_stA _ _ _ hs hr]
theorem shape (B : ℕ) : (collect B).LoopFree ∧ (collect B).CoinFree :=
  ⟨⟨by repeat' constructor,lf_stA ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,cf_stA ..⟩⟩
theorem count (B : ℕ) : (collect B).pcount=10*B+10 := by
  simp [collect,clearPorts,GGMRoutine.pcount_stA,pcount];omega
theorem fits (B : ℕ) (q st d stage reply : W) (hs : (encodeTuple [q,st]).length ≤ B)
    (hd : d.length≤B) (ha : stage.length≤B) (hr : reply.length≤B) :
    Fits (snapshot q st d stage reply) (fun _ => B) := by
  apply fits_upd <;> try assumption
  apply fits_upd <;> try assumption
  apply fits_upd <;> try assumption
  apply fits_upd <;> try assumption
  exact fits_lv (by simp) (by simp)
end Foundations.IDContinuationTapes
