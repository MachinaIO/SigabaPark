import Definitions.Def_Foundations_OTPublicationMachine

/-! Move the unopened ciphertext after the disclosed fixed-width item keys.
The adapter reads one frame, transfers an exactly determined key prefix, and
leaves the remaining ciphertext ordering unchanged. -/
namespace Foundations.OTPublication
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM

def reorderP (N K : ℕ) : Prog 42 :=
  rdN 1 0 39 (N+1) ⨾ mvL 41 0 K ⨾ frmN 41 1 N ⨾ mvL 41 0 N

theorem reorder_flags (N K : ℕ) : (reorderP N K).LoopFree ∧ (reorderP N K).CoinFree :=
  ⟨⟨lf_rdN ..,lf_mvL ..,lf_frmN ..,lf_mvL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_rdN ..)
    (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmN ..) (cf_mvL ..)))⟩

noncomputable def reorder (N K : ℕ) := pM (reorderP N K) N
theorem reorder_run (N K : ℕ) (c prefix' rest : W) (hp : prefix'.length=K)
    (hx : (MultiTapeTM.frame c ++ (prefix' ++ rest)).length≤N) :
    (reorder N K).run (MultiTapeTM.frame c ++ (prefix'++rest)) =
      PMF.pure (prefix'++MultiTapeTM.frame c++rest) := by
  have h := hx
  simp only [List.length_append,Prog.length_frame] at h
  rw [reorder,run_pM _ (reorder_flags ..).1 (reorder_flags ..).2 _ _ hx]
  simp only [reorderP,run_seq]
  rw [run_rdN (o:=1) (x:=0) (by decide) (by decide) (by decide) c (prefix'++rest) _ _ (by simp [inputStore])
    (by simp [inputStore]) (by omega)]
  rw [run_mvL (i:=41) (j:=0) (by decide),run_frmN (o:=41) (a:=1) (by decide) _ _ (by rw [run_mvL (by decide : (41:Fin 42) ≠ 0)]; simp [inputStore];omega),
    run_mvL (i:=41) (j:=0) (by decide)]
  simp [inputStore,List.take_left' hp,List.drop_left' hp,List.take_of_length_le (by omega : rest.length≤N)]

theorem reorder_cost (N K : ℕ) : (reorder N K).cost ≤ KM*(20*(N+K+1))^2 := by
  apply (cost_pM_le _ (reorder_flags ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [reorderP,pcount,pcount_rdN,pcount_mvL,pcount_frmN] <;> omega

end Foundations.OTPublication
