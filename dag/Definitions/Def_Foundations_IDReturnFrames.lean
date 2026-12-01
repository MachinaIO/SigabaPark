import Definitions.Def_Foundations_IDContinuationTapes
/-! # Restoring the adversary's answer and persistent state after local processing
The parser consumes two frames and clears any remaining bytes on scratch
tape 41. The execution law is total on all clock-bounded output words. -/
namespace Foundations.IDReturnFrames
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM EtMR ElGamalM GGMRoutine GGMHM GlueP
abbrev W := List Bool
def unpack (B : ℕ) : Prog 42 := GGMRoutine.stC (B+1) ⨾ .prim (.clear 41)
def response (w : W) := unframe w
def saved (w : W) := unframe (dropFrame w)
theorem unpack_run (B : ℕ) (q s w : W) (len : w.length≤B) :
    (unpack B).run (Function.update (GGMRoutine.vA q s) 41 w)=lv (response w) (saved w) := by
  unfold unpack GGMRoutine.stC
  simp only [run_seq]
  rw [HashSignS.run_rdN_gen (o:=(1:Fin 42)) (x:=41) (d:=3) (by decide) (by decide) (by decide) _ _
    (by simp [GGMRoutine.vA,lv]) (by simpa using Nat.lt_succ_of_le len)]
  rw [HashSignS.run_rdN_gen (o:=(2:Fin 42)) (x:=41) (d:=3) (by decide) (by decide) (by decide) _ _
    (by simp [GGMRoutine.vA,lv]) (by simpa using Nat.lt_succ_of_le ((HashSignS.length_dropFrame_le w).trans len))]
  funext i
  fin_cases i <;> rfl
theorem shape (B : ℕ) : (unpack B).LoopFree ∧ (unpack B).CoinFree :=
  ⟨⟨GGMRoutine.lf_stC _,trivial⟩,Bool.and_eq_true_iff.mpr ⟨GGMRoutine.cf_stC _,rfl⟩⟩
theorem count (B : ℕ) : (unpack B).pcount≤40*(B+1)+20 := by
  simp [unpack,GGMRoutine.stC,pcount,pcount_rdN];omega
theorem pair (a s : W) : response (encodeTuple [a,s])=a ∧ saved (encodeTuple [a,s])=s := by
  simp [response,saved,encodeTuple_cons,encodeTuple_nil]
end Foundations.IDReturnFrames
