import Definitions.Def_Foundations_RevocationTreeMachineCalls

/-! # Packing a subset-cover decryption request
After header selection, the tape contains a selected framed pair, the device's
fixed-width path-key array, and the encrypted body. The public selected depth
indexes the array. No secret key enters the program description.
-/
namespace Foundations.RevocationTree.Prep
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM

def core (pw : Word) (width depth N : ℕ) : Prog 42 :=
  rdL 1 39 N [4,5] ⨾ dropL 2 (depth*width) ⨾ mvL 6 2 width ⨾
    putW 7 pw ⨾ frmL 8 N [7,6,5] ⨾ frmL 41 N [8,3]

theorem core_flags (pw : Word) (w j N : ℕ) : (core pw w j N).LoopFree ∧ (core pw w j N).CoinFree := by
  refine ⟨⟨lf_rdL ..,lf_dropL ..,lf_mvL ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,?_⟩
  have c1 := cf_rdL (1 : Fin 42) 39 N [4,5]
  have c2 := cf_dropL (2 : Fin 42) (j*w)
  have c3 := cf_mvL (6 : Fin 42) 2 w
  have c4 := coinFree_putW (7 : Fin 42) pw
  have c5 := cf_frmL (8 : Fin 42) N [7,6,5]
  have c6 := cf_frmL (41 : Fin 42) N [8,3]
  simp only [Prog.CoinFree] at *
  simp [core,Prog.coinFreeB, *]

noncomputable def machine (pw : Word) (width depth N : ℕ) : Machine :=
  parseM [1,2,3] (core pw width depth N) N N

def bound (l w j N : ℕ) := KM*(100*N+2*w+j*w+l+50)^2

theorem cost (pw : Word) (w j N : ℕ) : (machine pw w j N).cost ≤ bound pw.length w j N := by
  apply (cost_parseM_le [1,2,3] (core_flags pw w j N).1 N N).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [core,pcount,pcount_rdL,pcount_dropL,pcount_mvL,pcount_putW,pcount_frmL,
    List.length_cons,List.length_nil]
  omega

theorem run_machine (p : Cipher.Params) (j N : ℕ) (u c ring body : Word)
    (key : Word) (hk : (ring.drop (j*p.keyLen)).take p.keyLen = key)
    (hit : (encodeTuple [u,c]).length < N)
    (hin : (encodeTuple [encodeTuple [u,c],ring,body]).length ≤ N)
    (hcall : (encodeTuple [Cipher.paramsWord p,key,c]).length ≤ N) :
    (machine (Cipher.paramsWord p) p.keyLen j N).run (encodeTuple [encodeTuple [u,c],ring,body]) =
      PMF.pure (Call.request p key c body) := by
  have allL := hin
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at allL hit hcall
  have hr := run_parseM [1,2,3] (by unfold Reserved; decide) _ (core_flags (Cipher.paramsWord p) p.keyLen j N).1 (core_flags ..).2 N N
    [encodeTuple [u,c],ring,body] rfl (by simp [encodeTuple_cons,encodeTuple_nil,length_frame];omega) hin
  rw [machine,hr]
  congr 1
  simp only [core,run_seq]
  rw [run_rdL (by decide) N [4,5] [u,c] [] _ rfl (by decide) (by decide)
    (by simp;omega) (by simp [ld,updApp]) (by simp [ld,updApp]),run_dropL,run_mvL (by decide : (6 : Fin 42) ≠ 2),
    run_putW,run_frmL_full 8 N [7,6,5] _ (by decide) (by decide) (by
      simp [ld,updApp,Function.update_apply,hk];omega)]
  rw [run_frmL 41 N [8,3] _ (by decide) (by decide) (by
    simp [ld,updApp,clrL,Function.update_apply,hk,encodeTuple_cons,encodeTuple_nil,length_frame];omega)]
  simp [Call.request,ld,updApp,clrL,Function.update_apply,hk]

end Foundations.RevocationTree.Prep
