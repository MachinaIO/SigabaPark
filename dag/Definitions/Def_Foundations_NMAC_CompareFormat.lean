import Definitions.Def_Foundations_NMAC_CompareEmit
import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_Impl_GGM_Pre
import SigabaNeoStd.Machines.Prog.Pass

/-! # Formatting a selected NMAC pair for the two-query tape machine -/
namespace Foundations.NMAC.ComparePhase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.ElGamalM Foundations.GlueP

def formatP (B lim : ℕ) : Prog 8 :=
  rdL 0 5 (B+1) [1,2] ⨾ frmN 3 1 B ⨾ frmN 4 2 B ⨾
    snocN 3 true lim ⨾ snocN 4 true lim

def ready (q r : List Bool) (lim : ℕ) : Store 8 :=
  Function.update (Function.update (fun _ => []) 3 (request q lim)) 4 (request r lim)

theorem run_formatP (B lim : ℕ) (q r : List Bool) (hq : q.length ≤ B) (hr : r.length ≤ B) :
    run (formatP B lim) (inputStore 0 (encodeTuple [q,r])) = ready q r lim := by
  let s := inputStore (0 : Fin 8) (encodeTuple [q,r])
  let t := Function.update (updApp s [1,2] [q,r]) 0 []
  have h : run (rdL 0 5 (B+1) [1,2]) s = t  := by
    apply run_rdL (x := 0) (d := 5) (by decide) (B+1) [1,2] [q,r] [] s rfl (by decide) (by decide)
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro w (rfl|rfl) <;> omega
    · simp [s,inputStore]
    · simp [s,inputStore]
  have ht1 : t 1 = q := by simp [t,s,inputStore,updApp]
  have ht2 : t 2 = r := by simp [t,s,inputStore,updApp]
  change run (formatP B lim) s = _
  rw [formatP,run_seq,h,run_seq,run_frmN (by decide) _ _ (ht1 ▸ hq),
    run_seq,run_frmN (by decide) _ _ (by simpa [ht2] using hr),
    run_seq,run_snocN,run_snocN]
  funext i
  fin_cases i <;> simp [ready,request,t,s,inputStore,updApp,Function.update_apply]

private theorem lfSnoc (i : Fin 8) (n : ℕ) : (snocN i true n).LoopFree := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,trivial⟩

theorem format_lf (B lim : ℕ) : (formatP B lim).LoopFree :=
  ⟨lf_rdL ..,lf_frmN ..,lf_frmN ..,lfSnoc ..,lfSnoc ..⟩

theorem format_cf (B lim : ℕ) : (formatP B lim).CoinFree := by
  unfold formatP
  simp only [Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true]
  exact ⟨cf_rdL ..,cf_frmN ..,cf_frmN ..,coinFree_snocN ..,coinFree_snocN ..⟩

theorem format_count (B lim : ℕ) : pcount (formatP B lim) = 26*B+2*lim+27 := by
  have hs (i : Fin 8) (m : ℕ) : pcount (snocN i true m) = m+1 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [snocN,pcount,ih]
  simp [formatP,pcount,pcount_rdL,pcount_frmN,hs]
  omega

def left : Fin 3 ↪ Fin 8 where
  toFun := ![6,3,5]
  inj' := by decide
def right : Fin 3 ↪ Fin 8 where
  toFun := ![7,4,5]
  inj' := by decide

theorem max_ready (B lim : ℕ) (q r : List Bool) (hq : q.length ≤ B) (hr : r.length ≤ B) :
    maxLen (ready q r lim) ≤ 2*B+1+lim := by
  apply maxLen_update_le
  · apply maxLen_update_le
    · simp [maxLen]
    · simp [request,length_frame]; omega
  · simp [request,length_frame]; omega

end Foundations.NMAC.ComparePhase
