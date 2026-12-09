import Definitions.Def_Foundations_SealedTagHistorySearch
import Definitions.Def_Foundations_SaltedForwardViews

/-! Recover a forged MAC message and tag using the full selected private
pad, even when the attempted payload differs in length from the original. -/
namespace Foundations.SealedTagStoredPad
open SigabaNeo Cslib Turing Tape Tape.Prog ElGamalM GlueP GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagRecordTape (privateWord)
def unmask (n t : ℕ) : Prog 42 :=
  keepP [1,2] ⨾ SealedTagExtraction.program n t
def body (B n t : ℕ) : Prog 42 :=
  .ifBlank 6 (.prim (.clear 41))
    (rdL 6 8 (B+1) [3,4] ⨾ .ifBlank 6 (.prim (.clear 41))
      (rdL 6 8 (B+1) [9,10,2] ⨾ unmask n t))
noncomputable def machine (B n t : ℕ) := parseM [1,6] (body B n t) (B+1) (4*B+2)
theorem shape (B n t : ℕ) : (body B n t).LoopFree ∧ (body B n t).CoinFree := by
  have z := SealedTagExtraction.shape n t
  refine ⟨⟨trivial,lf_rdL ..,trivial,lf_rdL ..,lf_keepP _,z.1⟩,?_⟩
  simp only [body,unmask,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,cf_rdL ..,trivial,cf_rdL ..,cf_keepP _,z.2⟩
def output (t : ℕ) (u : W) (r : Option Row) : W :=
  match r.bind Row.kept with
  | none => []
  | some (_,pad) =>
    let z := SealedTagExtraction.candidate t u pad
    encodeTuple [z.1,z.2]
theorem raw (n t : ℕ) (s : Store 42) (u pad : W) (hs : s 1=u) (hp : s 2=pad)
    (hu : u.length≤n) (hlen : pad.length≤n) :
    (unmask n t).run s 41 = encodeTuple [(SealedTagExtraction.candidate t u pad).1,(SealedTagExtraction.candidate t u pad).2] := by
  have eq : (keepP [1,2]).run s=ld [1,2] [u,pad] := by
    funext i;by_cases a : i=1 <;> by_cases b : i=2 <;> simp_all [run_keepP,ld,updApp,Function.update_apply]
  have H := SealedTagExtraction.law n t u pad hu hlen
  rw [SealedTagExtraction.machine,run_parseM _ (by unfold Reserved;decide) _ (SealedTagExtraction.shape ..).1
    (SealedTagExtraction.shape ..).2 _ _ _ rfl (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)] at H
  rw [unmask,run_seq,eq]
  have h₁ := congrArg PMF.support H
  simpa using h₁
theorem law (B n t : ℕ) (u : W) (r : Option Row) (hu : u.length≤B) (hn : u.length≤n)
    (row : ((r.map privateWord).getD []).length≤B)
    (pad : ∀ x∈r,∀ y∈x.kept,y.2.length≤n) :
    (machine B n t).run (encodeTuple [u,(r.map privateWord).getD []])=PMF.pure (output t u r) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro x h;simp at h;rcases h with rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  cases r with
  | none => simp [body,run_ifBlank,ld,updApp,run_prim,Prim.apply,output]
  | some r =>
    obtain ⟨iv,c,kept⟩ := r
    cases kept with
    | none =>
      change (encodeTuple [iv,c]).length≤B at row
      simp [GGM.length_encodeTuple'] at row
      let s := ld ([1,6] : List (Fin 42)) [u,encodeTuple [iv,c]]
      have non : s 6≠[] := by change encodeTuple [iv,c]≠[];simp [encodeTuple_cons,MultiTapeTM.frame]
      change (body B n t).run s 41=[]
      rw [body,run_ifBlank,if_neg non,run_seq,run_rdL (by decide) (B+1) [3,4] [iv,c] [] _ rfl (by decide) (by decide)
        (by simp;omega) (by simp [s,ld,updApp]) (by rfl)]
      simp [run_ifBlank,run_prim,Prim.apply]
    | some v =>
      obtain ⟨⟨m,tag⟩,w⟩ := v
      change (encodeTuple [iv,c,m,tag,w]).length≤B at row
      simp [GGM.length_encodeTuple'] at row
      let s := ld ([1,6] : List (Fin 42)) [u,encodeTuple [iv,c,m,tag,w]]
      have nz (a : W) (xs : List W) : encodeTuple (a::xs)≠[] := by simp [encodeTuple_cons,MultiTapeTM.frame]
      change (body B n t).run s 41=_
      rw [body,run_ifBlank,if_neg (show s 6≠[] from nz iv [c,m,tag,w]),run_seq,run_rdL (by decide) (B+1) [3,4] [iv,c] (encodeTuple [m,tag,w]) _ rfl
        (by decide) (by decide) (by simp;omega) (by simp [s,ld,updApp,encodeTuple_cons,encodeTuple_nil,List.append_assoc]) (by rfl),
        run_ifBlank,Function.update_self,if_neg (nz m [tag,w]),run_seq,run_rdL (by decide) (B+1) [9,10,2] [m,tag,w] [] _ rfl
        (by decide) (by decide) (by simp;omega) (by simp) (by rfl)]
      exact raw n t _ u w (by simp [s,ld,updApp]) (by simp [s,ld,updApp]) hn (pad _ rfl _ rfl)
theorem cost : ∃ K : ℕ,K=KM*512^2 ∧ ∀ B n t,(machine B n t).cost ≤ K*(B+n+t+1)^2 := by
  refine ⟨_,rfl,fun B n t => ?_⟩
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  rw [Nat.mul_assoc,←Nat.mul_pow]
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have h := pcount_keepP [1,2]
  simp [body,unmask,SealedTagExtraction.program,SealedTagExtraction.prepare,pcount,pcount_rdL,pcount_frmL,CWA.pcount_revN];omega
end Foundations.SealedTagStoredPad
